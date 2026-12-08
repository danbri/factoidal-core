//! The binary answer transport shared by the native desktop and UIKit hosts.
//!
//! `WebDocument.packAnswer` writes three little-endian words (total byte length,
//! padded JSON length, section count), the section lengths, the JSON, then each
//! section padded to a word boundary. Sections borrow the answer; their contents
//! and the choice of plain or composite rendering remain the engine's contract.

use serde_json::Value;

use crate::Scene;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn read_u32(bytes: &[u8], offset: usize) -> Result<u32> {
    let end = offset.checked_add(4).ok_or("frame offset overflow")?;
    let word = bytes
        .get(offset..end)
        .ok_or("truncated frame header")?
        .try_into()
        .map_err(|_| "invalid frame word")?;
    Ok(u32::from_le_bytes(word))
}

/// Decode the envelope without copying its binary sections. Validate all section
/// bounds before allocating the slice table: a malformed count or length must
/// not request an allocation based on an unchecked header.
pub fn decode_packet(packet: &[u8]) -> Result<(Value, Vec<&[u8]>)> {
    let total = usize::try_from(read_u32(packet, 0)?)?;
    let json_len = usize::try_from(read_u32(packet, 4)?)?;
    let section_count = usize::try_from(read_u32(packet, 8)?)?;
    if total != packet.len() || section_count > total.saturating_sub(12) / 4 {
        return Err("invalid Lean frame packet bounds".into());
    }
    let table_end = 12usize
        .checked_add(
            section_count
                .checked_mul(4)
                .ok_or("section table overflow")?,
        )
        .ok_or("section table overflow")?;
    let json_end = table_end
        .checked_add(json_len)
        .ok_or("frame JSON overflow")?;
    let json = packet
        .get(table_end..json_end)
        .ok_or("truncated Lean frame JSON")?;

    let section_end = |cursor: usize, len: usize| -> Result<usize> {
        let end = cursor.checked_add(len).ok_or("frame section overflow")?;
        let padded = end
            .checked_add((4 - len % 4) % 4)
            .ok_or("frame padding overflow")?;
        packet
            .get(cursor..padded)
            .ok_or("truncated Lean frame section or padding")?;
        Ok(padded)
    };
    let mut cursor = json_end;
    for index in 0..section_count {
        let len = usize::try_from(read_u32(packet, 12 + 4 * index)?)?;
        cursor = section_end(cursor, len)?;
    }
    if cursor != total {
        return Err("Lean frame packet has trailing or missing bytes".into());
    }

    let header = serde_json::from_slice(json)?;
    let mut sections = Vec::new();
    sections.try_reserve_exact(section_count)?;
    cursor = json_end;
    for index in 0..section_count {
        let len = usize::try_from(read_u32(packet, 12 + 4 * index)?)?;
        // The first pass checked both this slice and its following padding.
        sections.push(&packet[cursor..cursor + len]);
        cursor += len + (4 - len % 4) % 4;
    }
    Ok((header, sections))
}

fn section_index(value: &Value, name: &str) -> Result<usize> {
    value[name]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| format!("Lean frame has no valid {name}").into())
}

/// Materialise the raw scene words required by the current GPU upload API. Keep
/// the JSON header separate: browser metadata, animation state and shell fields
/// must survive the switch from JSON number arrays to binary scene sections.
pub fn scene_from_frame(header: &Value, sections: &[&[u8]]) -> Result<Scene> {
    if !header["dataSection"].is_number() {
        let keys = header
            .as_object()
            .map(|fields| fields.keys().cloned().collect::<Vec<_>>());
        if let Some(error) = header["error"].as_str() {
            return Err(format!("Lean refused GPU frame: {error}").into());
        }
        return Err(format!("Lean GPU frame has no dataSection; fields: {keys:?}").into());
    }
    let data_index = section_index(header, "dataSection")?;
    let tiles_index = section_index(header, "tilesSection")?;
    let data = *sections
        .get(data_index)
        .ok_or("invalid Lean data section")?;
    let tiles = *sections
        .get(tiles_index)
        .ok_or("invalid Lean tile section")?;
    if data.len() % 4 != 0 || tiles.len() % 4 != 0 {
        return Err("Lean GPU sections are not word aligned".into());
    }
    Ok(Scene {
        abi: header["abi"]
            .as_str()
            .ok_or("Lean frame has no scene ABI")?
            .to_owned(),
        width: u32::try_from(header["width"].as_u64().ok_or("Lean frame has no width")?)?,
        height: u32::try_from(
            header["height"]
                .as_u64()
                .ok_or("Lean frame has no height")?,
        )?,
        data: data
            .as_chunks::<4>()
            .0
            .iter()
            .map(|b| f32::from_le_bytes(*b))
            .collect(),
        tiles: tiles
            .as_chunks::<4>()
            .0
            .iter()
            .map(|b| u32::from_le_bytes(*b))
            .collect(),
        wgsl: header["wgsl"]
            .as_str()
            .ok_or("Lean frame has no WGSL shader")?
            .to_owned(),
        kinds: header["shaderKinds"]
            .as_u64()
            .and_then(|k| u32::try_from(k).ok())
            .unwrap_or(crate::SHADER_KINDS_ALL),
        form: header["shaderForm"]
            .as_u64()
            .and_then(|k| u32::try_from(k).ok())
            .unwrap_or(u32::MAX),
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
        let length = packet.len();
        set_word(&mut packet, 0, length);
        packet
    }

    fn set_word(packet: &mut [u8], offset: usize, value: usize) {
        packet[offset..offset + 4].copy_from_slice(&u32::try_from(value).unwrap().to_le_bytes());
    }

    #[test]
    fn packet_sections_borrow_the_answer_and_skip_padding() -> Result<()> {
        // An independent literal of packAnswer "{}" #[#[1,2,3], #[4,5,6,7]].
        let packet = [
            32, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, b'{', b'}', b' ', b' ', 1,
            2, 3, 0, 4, 5, 6, 7,
        ];
        let (header, sections) = decode_packet(&packet)?;
        assert_eq!(header, json!({}));
        assert_eq!(sections, [&[1, 2, 3][..], &[4, 5, 6, 7][..]]);
        assert_eq!(sections[0].as_ptr(), packet[24..].as_ptr());
        assert_eq!(sections[1].as_ptr(), packet[28..].as_ptr());
        Ok(())
    }

    #[test]
    fn packet_accepts_zero_or_many_sections_and_retains_metadata() -> Result<()> {
        let header = json!({"nativeAnimation":true,"nativeScroll":{"offset":32},
            "shell":{"loading":true},"nativeLinkFrame":9,"frameClass":{"kind":"same"}});
        for sections in [
            vec![],
            vec![&b""[..]],
            vec![&b"a"[..], &b"bc"[..], &b"def"[..], &b"ghij"[..], &b""[..]],
        ] {
            let bytes = wire(&header, &sections);
            let (decoded, borrowed) = decode_packet(&bytes)?;
            assert_eq!(decoded, header);
            assert_eq!(borrowed, sections);
        }
        Ok(())
    }

    #[test]
    fn packet_rejects_truncation_including_section_padding() {
        let valid = wire(&json!({}), &[b"one", b"two"]);
        for length in 0..valid.len() {
            assert!(decode_packet(&valid[..length]).is_err(), "length {length}");
            if length >= 4 {
                let mut shortened = valid[..length].to_vec();
                set_word(&mut shortened, 0, length);
                assert!(
                    decode_packet(&shortened).is_err(),
                    "adjusted length {length}"
                );
            }
        }
    }

    #[test]
    fn packet_rejects_unbounded_counts_lengths_and_extra_bytes() {
        let valid = wire(&json!({}), &[b"one"]);
        // Total, JSON length, section count and first section length respectively.
        for offset in [0, 4, 8, 12] {
            let mut invalid = valid.clone();
            invalid[offset..offset + 4].copy_from_slice(&u32::MAX.to_le_bytes());
            assert!(decode_packet(&invalid).is_err(), "word at {offset}");
        }
        let mut trailing = valid;
        trailing.extend_from_slice(&[0; 4]);
        let length = trailing.len();
        set_word(&mut trailing, 0, length);
        assert!(decode_packet(&trailing).is_err());
        let mut invalid_json = wire(&json!({}), &[]);
        invalid_json[12] = b'!';
        assert!(decode_packet(&invalid_json).is_err());
    }

    #[test]
    fn json_binary32_midpoints_match_the_engine_binary_words() -> Result<()> {
        // SVG.lean's Scene.jsonWith/.decimal uses floatJSONList (javaDoubleString
        // of the original binary64 bits); Scene.float32Bytes uses pushF32 and
        // Float.toFloat32 directly. This value is an actual mixed HTML/SVG
        // frame word, exactly halfway between binary32 0x43e91724/0x43e91725.
        // serde_json without float_roundtrip rounds the decimal one binary64
        // ULP upwards before the f32 cast, changing the GPU word. Require exact
        // ties-to-even conversion, not a numerical tolerance in the comparator.
        // The scene formatter also emits -0.0 for exact negative zero; its old
        // integer shortcut emitted 0 and erased the sign before parsing.
        let reference: Value = serde_json::from_str(
            r#"{"abi":"lean-svg-v1","width":960,"height":720,"wgsl":"shader",
            "data":[466.18080139160156,-466.18080139160156,466.1808013916016,-0.0,0],
            "tiles":[0]}"#,
        )?;
        assert_eq!(
            reference["data"][0].as_f64().unwrap().to_bits(),
            0x407d22e490000000
        );
        assert_eq!(
            reference["data"][3].as_f64().unwrap().to_bits(),
            1_u64 << 63
        );
        assert_eq!(reference["data"][4].as_f64().unwrap().to_bits(), 0);
        let expected: Scene = serde_json::from_value(reference)?;
        let words = [0x43e91724_u32, 0xc3e91724, 0x43e91725, 0x80000000, 0];
        let data: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let tiles = 0_u32.to_le_bytes();
        let header = json!({"abi":"lean-svg-v1","width":960,"height":720,"wgsl":"shader",
            "dataSection":0,"tilesSection":1});
        let bytes = wire(&header, &[&data, &tiles]);
        let (decoded, sections) = decode_packet(&bytes)?;
        let actual = scene_from_frame(&decoded, &sections)?;
        assert_eq!(
            actual
                .data
                .iter()
                .map(|word| word.to_bits())
                .collect::<Vec<_>>(),
            expected
                .data
                .iter()
                .map(|word| word.to_bits())
                .collect::<Vec<_>>()
        );
        assert_eq!(actual.tiles, expected.tiles);
        Ok(())
    }

    #[test]
    fn binary_scene_matches_json_scene_without_losing_browser_fields() -> Result<()> {
        let text = json!({"abi":"lean-svg-v1","width":402,"height":778,"wgsl":"shader",
            "data":[0.0,-0.0,1.5,-3.25],"tiles":[0,1,4294967295u32],
            "nativeAnimation":true,"nativeScroll":{"offset":32},"nativeLinkFrame":7});
        let expected: Scene = serde_json::from_value(text.clone())?;
        let mut head = text.clone();
        let fields = head.as_object_mut().unwrap();
        fields.remove("data");
        fields.remove("tiles");
        fields.insert("dataSection".into(), json!(1));
        fields.insert("tilesSection".into(), json!(2));
        let data: Vec<_> = expected.data.iter().flat_map(|n| n.to_le_bytes()).collect();
        let tiles: Vec<_> = expected
            .tiles
            .iter()
            .flat_map(|n| n.to_le_bytes())
            .collect();
        let bytes = wire(&head, &[b"unrelated section", &data, &tiles]);
        let (decoded, sections) = decode_packet(&bytes)?;
        let actual = scene_from_frame(&decoded, &sections)?;
        assert_eq!(actual.abi, expected.abi);
        assert_eq!(
            [actual.width, actual.height],
            [expected.width, expected.height]
        );
        assert_eq!(actual.wgsl, expected.wgsl);
        assert_eq!(actual.tiles, expected.tiles);
        assert_eq!(
            actual.data.iter().map(|n| n.to_bits()).collect::<Vec<_>>(),
            expected
                .data
                .iter()
                .map(|n| n.to_bits())
                .collect::<Vec<_>>()
        );
        assert_eq!(decoded, head);
        assert_eq!(decoded["nativeScroll"], text["nativeScroll"]);
        assert_eq!(decoded["nativeLinkFrame"], text["nativeLinkFrame"]);
        Ok(())
    }

    #[test]
    fn scene_rejects_missing_invalid_or_unaligned_sections_and_dimensions() {
        let head = json!({"abi":"lean-svg-v1","width":402,"height":778,"wgsl":"shader",
            "dataSection":0,"tilesSection":1});
        let word = [0; 4];
        let sections = [&word[..], &word[..]];
        assert!(scene_from_frame(&head, &sections[..1]).is_err());
        assert!(scene_from_frame(&head, &[&word[..3], &word]).is_err());
        assert!(scene_from_frame(&head, &[&word, &word[..3]]).is_err());
        for (field, value) in [
            ("dataSection", json!(-1)),
            ("dataSection", json!(0.5)),
            ("tilesSection", json!(2)),
            ("width", json!(4294967296u64)),
            ("height", json!(-1)),
            ("abi", Value::Null),
            ("wgsl", Value::Null),
        ] {
            let mut invalid = head.clone();
            invalid[field] = value;
            assert!(scene_from_frame(&invalid, &sections).is_err(), "{field}");
        }
        let error = scene_from_frame(&json!({"error":"scene is too large"}), &[]);
        assert_eq!(
            error.err().unwrap().to_string(),
            "Lean refused GPU frame: scene is too large"
        );
    }
}
