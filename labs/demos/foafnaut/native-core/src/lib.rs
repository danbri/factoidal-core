//! Portable native-host transport for BubblePopKit.
//!
//! Browser decisions and UI remain in the Lean engine. This crate owns the
//! engine's C session and reply lifetimes and decodes its scene transport. It
//! has no window system, dynamic loader, filesystem, network or GPU backend.
//! Platform adapters supply the same function table for static or dynamic
//! engine linkage.

#![forbid(unsafe_op_in_unsafe_fn)]

pub mod caret;
pub mod context_menu;
pub mod document;
pub mod feeds;
pub mod fonts;
pub mod frames;
pub mod frame_packet;
pub mod input;
pub mod loading;
pub mod navigation;
pub mod pod;
pub mod presentation;
pub mod profile_files;
pub mod query;
pub mod render;
pub mod runtime;
pub mod script_network;
pub mod selection;
pub mod session;
pub mod system_fonts;

pub use session::{FrameAnswer, Session, SessionApi, SessionId, TextAnswer};

pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// The scene emitted by the engine. Platform GPU adapters execute these words
/// and shader; they do not reconstruct page layout or browser UI.
#[derive(Clone, Debug, serde::Deserialize)]
pub struct Scene {
    pub abi: String,
    pub width: u32,
    pub height: u32,
    pub data: Vec<f32>,
    pub tiles: Vec<u32>,
    pub wgsl: String,
    /// The draw kinds that `wgsl` holds code for (`shaderKinds`, a bit set; `SHADER_KINDS_ALL`
    /// when the engine did not send it). A pipeline of the same `form` whose kinds hold these
    /// draws the same pixels (issue 1495).
    #[serde(rename = "shaderKinds", default = "all_kinds")]
    pub kinds: u32,
    /// The shader form (`shaderForm`): 0 plain, else the group stack depth of the grouped form;
    /// `u32::MAX` when the engine did not send it (then only the exact text is used).
    #[serde(rename = "shaderForm", default = "unknown_form")]
    pub form: u32,
}

fn all_kinds() -> u32 {
    SHADER_KINDS_ALL
}

fn unknown_form() -> u32 {
    u32::MAX
}

/// Every draw kind of the scene shader (`NativeSVG.shaderKindsAll`).
pub const SHADER_KINDS_ALL: u32 = 63;

/// True when a shader with kinds `have` draws every record of a scene with kinds `need`.
pub fn kinds_cover(have: u32, need: u32) -> bool {
    have & need == need
}

/// Device facts passed to the engine's render-plan operation.
#[derive(Clone, Copy, Debug)]
pub struct DeviceLimits {
    pub uniform_bytes: u32,
    pub texture_dimension: u32,
    pub storage_bytes: u32,
    pub buffer_bytes: u32,
}

#[cfg(test)]
mod kinds_tests {
    use super::*;

    /// A shader covers a scene when it holds every kind bit of the scene (issue 1495).
    #[test]
    fn kinds_cover_is_bit_inclusion() {
        assert!(kinds_cover(SHADER_KINDS_ALL, 0));
        assert!(kinds_cover(SHADER_KINDS_ALL, 8 | 16 | 32));
        assert!(kinds_cover(8, 8));
        assert!(kinds_cover(8, 0));
        assert!(!kinds_cover(8, 16));
        assert!(!kinds_cover(8 | 16, 8 | 32));
    }
}
