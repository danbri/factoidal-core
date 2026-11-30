use serde_json::Value;

use super::Result;

const WORD_BYTES: usize = 4;
const HEADER_WORDS: usize = 3;
const SCENE_SECTIONS: usize = 4;

pub(crate) struct SceneSections<'a> {
    pub(crate) data: &'a [u8],
    pub(crate) tiles: &'a [u8],
}

pub(crate) struct LayerPacket<'a> {
    pub(crate) head: Value,
    pub(crate) page: SceneSections<'a>,
    pub(crate) chrome: SceneSections<'a>,
}

impl<'a> LayerPacket<'a> {
    pub(super) fn decode(mut bytes: &'a [u8], size: [u32; 2]) -> Result<Self> {
        // WebDocument.packAnswer puts the total, JSON size and section count
        // before the section lengths. The JSON size already includes padding.
        let [total, head_size, section_count] = take_words::<HEADER_WORDS>(&mut bytes)?;
        if total != bytes.len() + HEADER_WORDS * WORD_BYTES || head_size % WORD_BYTES != 0 {
            return Err("invalid native layer packet length or JSON alignment".into());
        }
        if section_count == 0 && head_size == bytes.len() {
            let head: Value = serde_json::from_slice(bytes)?;
            if let Some(error) = head["error"].as_str() {
                return Err(error.to_owned().into());
            }
        }
        if section_count != SCENE_SECTIONS {
            return Err("expected four full native scene sections".into());
        }
        let lengths = take_words::<SCENE_SECTIONS>(&mut bytes)?;
        let (json, mut rest) = bytes
            .split_at_checked(head_size)
            .ok_or("native layer JSON extends past the packet")?;
        let head: Value = serde_json::from_slice(json)?;
        let mut sections = [b"".as_slice(); SCENE_SECTIONS];
        for (section, length) in sections.iter_mut().zip(lengths) {
            if length == 0 || length % WORD_BYTES != 0 {
                return Err("native scene section is empty or unaligned".into());
            }
            (*section, rest) = rest
                .split_at_checked(length)
                .ok_or("native scene section extends past the packet")?;
        }
        if !rest.is_empty() {
            return Err("unused bytes in native layer packet".into());
        }
        let band_height = dimension(&head["layers"], "bandHeight")?;
        let chrome_height = dimension(&head["layers"], "top")?.max(1);
        if head["layers"]["composite"]
            .as_str()
            .is_none_or(str::is_empty)
        {
            return Err("missing native band composite shader".into());
        }
        let page = scene(&head["page"], &sections, [size[0], band_height], 0)?;
        let chrome = scene(&head["chrome"], &sections, [size[0], chrome_height], 2)?;
        Ok(Self { head, page, chrome })
    }
}

fn take_words<const N: usize>(bytes: &mut &[u8]) -> Result<[usize; N]> {
    let (words, remaining) = bytes
        .split_at_checked(N * WORD_BYTES)
        .ok_or("truncated native layer packet header")?;
    let mut result = [0; N];
    for (slot, word) in result.iter_mut().zip(words.as_chunks::<WORD_BYTES>().0) {
        *slot = usize::try_from(u32::from_le_bytes(*word))?;
    }
    *bytes = remaining;
    Ok(result)
}

fn dimension(head: &Value, field: &str) -> Result<u32> {
    Ok(u32::try_from(
        head[field]
            .as_u64()
            .ok_or("missing native layer dimension")?,
    )?)
}

fn scene<'a>(
    head: &Value,
    sections: &[&'a [u8]; SCENE_SECTIONS],
    size: [u32; 2],
    first: usize,
) -> Result<SceneSections<'a>> {
    if head["abi"] != "lean-svg-v1"
        || head["wgsl"].as_str().is_none_or(str::is_empty)
        || size.contains(&0)
        || [dimension(head, "width")?, dimension(head, "height")?] != size
        || head["dataSection"].as_u64() != Some(first as u64)
        || head["tilesSection"].as_u64() != Some((first + 1) as u64)
    {
        return Err("invalid native band scene descriptor".into());
    }
    let data = sections[first];
    if data
        .as_chunks::<WORD_BYTES>()
        .0
        .iter()
        .any(|word| !f32::from_le_bytes(*word).is_finite())
    {
        return Err("non-finite native scene parameter".into());
    }
    Ok(SceneSections {
        data,
        tiles: sections[first + 1],
    })
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn wire(head: &Value, sections: &[&[u8]]) -> Vec<u8> {
        let mut json = serde_json::to_vec(head).unwrap();
        json.resize(json.len().next_multiple_of(4), b' ');
        let mut packet = Vec::new();
        for word in [0, json.len(), sections.len()]
            .into_iter()
            .chain(sections.iter().map(|bytes| bytes.len()))
        {
            packet.extend_from_slice(&u32::try_from(word).unwrap().to_le_bytes());
        }
        packet.extend_from_slice(&json);
        for bytes in sections {
            packet.extend_from_slice(bytes);
            packet.resize(packet.len().next_multiple_of(4), 0);
        }
        let total = u32::try_from(packet.len()).unwrap();
        packet[..4].copy_from_slice(&total.to_le_bytes());
        packet
    }

    fn head() -> Value {
        json!({
            "layers":{"bandHeight":600,"top":50,"composite":"composite"},
            "nativeBand":{"token":7,"offset":32},
            "page":{"abi":"lean-svg-v1","wgsl":"page","width":300,"height":600,
                "dataSection":0,"tilesSection":1},
            "chrome":{"abi":"lean-svg-v1","wgsl":"chrome","width":300,"height":50,
                "dataSection":2,"tilesSection":3},
        })
    }

    #[test]
    fn layer_packet_views_keep_the_four_sections_and_receipt() -> Result<()> {
        let data = 1.0f32.to_le_bytes();
        let tiles = u32::MAX.to_le_bytes();
        let packet = wire(&head(), &[&data, &tiles, &data, &tiles]);
        let layers = LayerPacket::decode(&packet, [300, 200])?;
        assert_eq!(layers.head["nativeBand"]["token"], 7);
        assert_eq!(layers.page.data, data);
        assert_eq!(layers.chrome.tiles, tiles);
        assert_eq!(
            layers.chrome.tiles.as_ptr(),
            packet[packet.len() - 4..].as_ptr()
        );
        Ok(())
    }

    #[test]
    fn layer_packet_rejects_bad_scene_bounds_alignment_and_indices() {
        let data = 1.0f32.to_le_bytes();
        let tiles = u32::MAX.to_le_bytes();
        let sections = [&data[..], &tiles[..], &data[..], &tiles[..]];
        let valid = wire(&head(), &sections);
        for length in [0, 11, 12, valid.len() - 1] {
            assert!(LayerPacket::decode(&valid[..length], [300, 200]).is_err());
        }
        let mut unaligned_head = valid.clone();
        unaligned_head[4] ^= 1;
        let mut out_of_range = valid.clone();
        out_of_range[12..16].copy_from_slice(&u32::MAX.to_le_bytes());
        let mut wrong_scene = head();
        wrong_scene["chrome"]["dataSection"] = json!(0);
        for packet in [
            unaligned_head,
            out_of_range,
            wire(&head(), &[&data[..3], &tiles, &data, &tiles]),
            wire(&head(), &[&f32::NAN.to_le_bytes(), &tiles, &data, &tiles]),
            wire(&wrong_scene, &sections),
            wire(&head(), &sections[..3]),
        ] {
            assert!(LayerPacket::decode(&packet, [300, 200]).is_err());
        }
        assert!(LayerPacket::decode(&valid, [301, 200]).is_err());
    }

    #[test]
    fn layer_packet_releases_c_allocation_once_on_each_exit() -> Result<()> {
        use std::ffi::c_char;
        use std::ptr::NonNull;
        use std::sync::atomic::{AtomicUsize, Ordering};

        use crate::engine::OwnedLayerAnswer;

        static RELEASES: AtomicUsize = AtomicUsize::new(0);

        unsafe extern "C" fn counted_free(bytes: *mut c_char) {
            RELEASES.fetch_add(1, Ordering::SeqCst);
            // SAFETY: owned() passes a libc allocation.
            unsafe { libc::free(bytes.cast()) };
        }

        fn owned(bytes: &[u8]) -> Result<OwnedLayerAnswer> {
            // SAFETY: malloc either supplies this many bytes or returns null.
            let data = NonNull::new(unsafe { libc::malloc(bytes.len()) })
                .ok_or("test allocation failed")?
                .cast();
            // SAFETY: the input and the new allocation are distinct and valid.
            unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), data.as_ptr(), bytes.len()) };
            Ok(OwnedLayerAnswer(data, counted_free))
        }

        let word = 0u32.to_le_bytes();
        let bytes = wire(&head(), &[word.as_slice(); 4]);
        let length = u32::try_from(bytes.len())?;
        owned(&bytes)?.with_packet(length, [300, 200], |_| Ok(()))?;
        assert_eq!(RELEASES.load(Ordering::SeqCst), 1);

        let error = owned(&bytes)?.with_packet(length, [300, 200], |_| -> Result<()> {
            Err("consumer refused the frame".into())
        });
        assert!(error.is_err());
        assert_eq!(RELEASES.load(Ordering::SeqCst), 2);

        let malformed = owned(&[0; 12])?.with_packet(12, [300, 200], |_| -> Result<()> {
            panic!("the adapter passed a malformed packet to the consumer")
        });
        assert!(malformed.is_err());
        assert_eq!(RELEASES.load(Ordering::SeqCst), 3);
        Ok(())
    }

    #[test]
    fn layer_packet_delivers_lean_error_messages() {
        let bytes = wire(&json!({"error":"scene is too large"}), &[]);
        match LayerPacket::decode(&bytes, [300, 200]) {
            Err(error) => assert_eq!(error.to_string(), "scene is too large"),
            Ok(_) => panic!("a Lean error is not a scene"),
        }
    }
}
