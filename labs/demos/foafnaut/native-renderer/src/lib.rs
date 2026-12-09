//! One GPU executor and compositor for native BubblePopKit hosts.
//!
//! Platform adapters create their window surface and supply `RenderEngine`.
//! The engine chooses its rendering plan and emits the scene and shaders. This
//! crate validates that transport and executes the plan with the selected wgpu
//! backend. It has no desktop-library loader or UIKit dependency.

use std::ffi::CStr;

use bubblepop_native_core::{DeviceLimits, Result};
use serde_json::Value;

pub mod canvas_gpu;
pub mod frame;
pub mod gpu;
pub mod layers;
pub mod page_gpu;

/// The engine's render-plan operation, independent of how its C ABI is linked.
/// A host forwards these values to the existing Lean operation unchanged.
pub trait RenderEngine {
    fn render_plan(
        &self,
        mode: &CStr,
        format: &CStr,
        size: [u32; 2],
        floats: u32,
        limits: &DeviceLimits,
    ) -> Result<Value>;
}
