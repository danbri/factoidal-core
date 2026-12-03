//! The binary frame packet of `web_session_call_bin`: three little-endian u32
//! words (total length, head JSON length, section count), the section lengths,
//! the head JSON, then the sections, each padded to 4 bytes. The head names the
//! data section and the tile section of a GPU frame and carries the WGSL text.
//!
//! Shared by the iOS view host (`tools/ios/view-host`) and the GPU work tool
//! (`labs/demos/foafnaut/native-desktop/gpu-proxy`), so both turn a packet into a
//! `gpu::Scene` with the same checks.

use serde_json::Value;

use crate::gpu;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn section_index(value: &Value, name: &str) -> Result<usize> {
    value[name].as_u64().and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| format!("Lean frame has no valid {name}").into())
}

/// The head JSON and the sections of one packet. A packet whose words do not
/// add up to its length is refused.
pub fn decode_packet(packet: &[u8]) -> Result<(Value, Vec<&[u8]>)> {
    fn read_u32(bytes: &[u8], offset: usize) -> Result<u32> {
        let end = offset.checked_add(4).ok_or("frame offset overflow")?;
        let word: [u8; 4] = bytes.get(offset..end).ok_or("truncated frame header")?
            .try_into().map_err(|_| "invalid frame word")?;
        Ok(u32::from_le_bytes(word))
    }

    let total = usize::try_from(read_u32(packet, 0)?)?;
    let json_len = usize::try_from(read_u32(packet, 4)?)?;
    let section_count = usize::try_from(read_u32(packet, 8)?)?;
    if total != packet.len() || section_count > (total.saturating_sub(12)) / 4 {
        return Err("invalid Lean frame packet bounds".into());
    }
    let mut cursor = 12usize.checked_add(section_count.checked_mul(4).ok_or("section table overflow")?)
        .ok_or("section table overflow")?;
    let json_end = cursor.checked_add(json_len).ok_or("frame JSON overflow")?;
    let json = packet.get(cursor..json_end).ok_or("truncated Lean frame JSON")?;
    let header: Value = serde_json::from_slice(json)?;
    cursor = json_end;
    let mut sections = Vec::with_capacity(section_count);
    for index in 0..section_count {
        let len = usize::try_from(read_u32(packet, 12 + 4 * index)?)?;
        let end = cursor.checked_add(len).ok_or("frame section overflow")?;
        sections.push(packet.get(cursor..end).ok_or("truncated Lean frame section")?);
        cursor = end.checked_add((4 - len % 4) % 4).ok_or("frame padding overflow")?;
    }
    if cursor != total {
        return Err("Lean frame packet has trailing or missing bytes".into());
    }
    Ok((header, sections))
}

/// The GPU scene of a decoded packet: the data and tile sections that the head
/// names, the size and the WGSL text.
pub fn scene_from_frame(header: &Value, sections: &[&[u8]]) -> Result<gpu::Scene> {
    if !header["dataSection"].is_number() {
        let keys = header.as_object().map(|fields| fields.keys().cloned().collect::<Vec<_>>());
        if let Some(error) = header["error"].as_str() {
            return Err(format!("Lean refused GPU frame: {error}").into());
        }
        return Err(format!("Lean GPU frame has no dataSection; fields: {keys:?}").into());
    }
    let data_index = section_index(header, "dataSection")?;
    let tiles_index = section_index(header, "tilesSection")?;
    let data = *sections.get(data_index).ok_or("invalid Lean data section")?;
    let tiles = *sections.get(tiles_index).ok_or("invalid Lean tile section")?;
    if data.len() % 4 != 0 || tiles.len() % 4 != 0 {
        return Err("Lean GPU sections are not word aligned".into());
    }
    let scene = gpu::Scene {
        abi: header["abi"].as_str().ok_or("Lean frame has no scene ABI")?.to_owned(),
        width: u32::try_from(header["width"].as_u64().ok_or("Lean frame has no width")?)?,
        height: u32::try_from(header["height"].as_u64().ok_or("Lean frame has no height")?)?,
        data: data.chunks_exact(4).map(|b| f32::from_le_bytes([b[0],b[1],b[2],b[3]])).collect(),
        tiles: tiles.chunks_exact(4).map(|b| u32::from_le_bytes([b[0],b[1],b[2],b[3]])).collect(),
        wgsl: header["wgsl"].as_str().ok_or("Lean frame has no WGSL shader")?.to_owned(),
    };
    Ok(scene)
}
