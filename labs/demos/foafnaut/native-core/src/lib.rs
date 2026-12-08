//! Portable native-host transport for BubblePopKit.
//!
//! Browser decisions and UI remain in the Lean engine. This crate owns the
//! engine's C session and reply lifetimes and decodes its scene transport. It
//! has no window system, dynamic loader, filesystem, network or GPU backend.
//! Platform adapters supply the same function table for static or dynamic
//! engine linkage.

#![forbid(unsafe_op_in_unsafe_fn)]

pub mod context_menu;
pub mod document;
pub mod fonts;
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
}

/// Device facts passed to the engine's render-plan operation.
#[derive(Clone, Copy, Debug)]
pub struct DeviceLimits {
    pub uniform_bytes: u32,
    pub texture_dimension: u32,
    pub storage_bytes: u32,
    pub buffer_bytes: u32,
}
