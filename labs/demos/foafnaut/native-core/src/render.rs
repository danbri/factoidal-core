//! Facts carried between a host and the engine's compositor protocol.
//!
//! The engine chooses layers and fallback policy. Hosts report their actual
//! resources and retain the session/document lifetime that owns each raster ID.

use serde_json::{Map, Value};

use crate::{Result, SessionId};

/// Raster IDs belong to one engine session and one committed document.
/// Holding the session token prevents identity reuse after the native handle
/// is freed. A host increments `generation` when it replaces a document in a
/// session; hosts which create a fresh session may use generation zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameOwner {
    session: SessionId,
    generation: u64,
}

impl FrameOwner {
    pub fn new(session: SessionId, generation: u64) -> Self {
        Self {
            session,
            generation,
        }
    }

    /// The engine session of the frames (the key of its page GPU tables, issue 1311).
    pub fn session(&self) -> &SessionId {
        &self.session
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequestKind {
    Query,
    Render,
    /// The same render request after the host refused its composite payload.
    Plain,
}

/// Optional device facts supplied by the platform adapter, without a Rust
/// interpretation of their consequences for the engine's layer policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayerDeviceState {
    pub memory_available_bytes: u64,
    pub memory_warning: bool,
    pub low_power_mode: bool,
    pub thermal_state: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayerLimits {
    pub texture_dimension: Option<u32>,
    pub layer_bytes: u64,
    pub page_bytes: u64,
    pub device: Option<LayerDeviceState>,
}

impl LayerLimits {
    pub fn fields(self) -> Map<String, Value> {
        let mut fields = Map::new();
        if let Some(dimension) = self.texture_dimension {
            fields.insert("textureDimension".into(), dimension.into());
        }
        fields.insert("layerBytes".into(), self.layer_bytes.into());
        fields.insert("pageBytes".into(), self.page_bytes.into());
        if let Some(device) = self.device {
            fields.insert(
                "memoryAvailableBytes".into(),
                device.memory_available_bytes.into(),
            );
            fields.insert("memoryWarning".into(), device.memory_warning.into());
            fields.insert("lowPowerMode".into(), device.low_power_mode.into());
            fields.insert("thermalState".into(), device.thermal_state.into());
        }
        fields
    }
}

/// A snapshot of the GPU resources actually held for the active `FrameOwner`.
/// It contains no borrowed device or engine state and makes no page decisions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerRequest {
    pub enabled: bool,
    pub have: Vec<u32>,
    pub shaders: u32,
    /// `rasterShaderKinds`: the raster shader keys (`2 * kinds + grouped`) the host holds. A
    /// host that sends it gets for each raster the shader of its own kinds (issue 1495).
    pub shader_kinds: Vec<u32>,
    /// The canvas images the renderer holds and the canvas shader version (contract 9.12).
    pub canvas_images: Vec<u32>,
    pub canvas_shaders: u32,
    pub limits: LayerLimits,
}

impl LayerRequest {
    /// Add the existing compositor fields without changing any browser input.
    /// Only a render carries the caller's one-shot refusal receipt. Plain retry
    /// changes the compositor opt-in and retains the frozen clock/scroll data.
    pub fn augment(
        &self,
        request: &mut Value,
        kind: RequestKind,
        refused: Option<&[u32]>,
    ) -> Result<()> {
        if !self.enabled {
            return Ok(());
        }
        let fields = request
            .as_object_mut()
            .ok_or("request is not a JSON object")?;
        // A request can itself have come from an earlier augmentation. Refusal
        // ownership belongs to this render, never to reused JSON or a query.
        fields.remove("compositeRefused");
        if kind == RequestKind::Plain {
            fields.insert("compositeLayers".into(), 0.into());
            return Ok(());
        }
        fields.insert("compositeLayers".into(), 1.into());
        // The renderer takes pixel rasters and pixel updates (contract 9.11 of the layers
        // record): a page canvas is a texture that it keeps (issue
        // https://github.com/danbri/factoidal-core/issues/1502).
        fields.insert("compositeCanvas".into(), true.into());
        // It draws page canvas ops on its GPU (contract 9.12, issue 1502): the engine keeps the
        // draws of each canvas and sends them in place of its pixels.
        fields.insert("gpuCanvas".into(), true.into());
        fields.insert("canvasImages".into(), Value::from(self.canvas_images.clone()));
        fields.insert("canvasShaders".into(), self.canvas_shaders.into());
        fields.insert("compositeHave".into(), Value::from(self.have.clone()));
        fields.insert("compositeShaders".into(), self.shaders.into());
        fields.insert("rasterShaderKinds".into(), Value::from(self.shader_kinds.clone()));
        fields.insert("layerLimits".into(), Value::Object(self.limits.fields()));
        if kind == RequestKind::Render
            && let Some(ids) = refused
        {
            fields.insert("compositeRefused".into(), Value::from(ids.to_vec()));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn facts() -> LayerRequest {
        LayerRequest {
            enabled: true,
            have: vec![7, 19],
            shaders: 2,
            shader_kinds: vec![126, 127],
            canvas_images: Vec::new(),
            canvas_shaders: 0,
            limits: LayerLimits {
                texture_dimension: Some(4096),
                layer_bytes: 100,
                page_bytes: 200,
                device: Some(LayerDeviceState {
                    memory_available_bytes: 300,
                    memory_warning: true,
                    low_power_mode: false,
                    thermal_state: 2,
                }),
            },
        }
    }

    #[test]
    fn fallback_replays_browser_inputs_and_only_render_sends_refusal() {
        let original = json!({"op":"render","shell":{"scroll":17},"wheelMotion":-4,
            "timelineMs":123,"animationTime":456,"nativeLinkFrame":8,
            "find":{"text":"é"},"selection":[2,3],"layoutSections":true});
        let facts = facts();
        let mut render = original.clone();
        facts
            .augment(&mut render, RequestKind::Render, Some(&[19]))
            .unwrap();
        assert_eq!(render["compositeRefused"], json!([19]));
        assert_eq!(render["compositeHave"], json!([7, 19]));
        assert_eq!(render["compositeCanvas"], true);
        assert_eq!(render["gpuCanvas"], true);
        assert_eq!(render["layerLimits"]["memoryWarning"], true);
        let mut reused = render.clone();
        facts
            .augment(&mut reused, RequestKind::Query, None)
            .unwrap();
        assert!(reused.get("compositeRefused").is_none());
        reused = render.clone();
        facts
            .augment(&mut reused, RequestKind::Render, None)
            .unwrap();
        assert!(reused.get("compositeRefused").is_none());
        let mut query = original.clone();
        facts
            .augment(&mut query, RequestKind::Query, Some(&[19]))
            .unwrap();
        assert!(query.get("compositeRefused").is_none());
        let mut plain = original.clone();
        facts.augment(&mut plain, RequestKind::Plain, None).unwrap();
        assert_eq!(plain["compositeLayers"], 0);
        plain.as_object_mut().unwrap().remove("compositeLayers");
        assert_eq!(plain, original);
    }

    #[test]
    fn disabled_transport_leaves_requests_unchanged_and_unknown_facts_absent() {
        let mut facts = facts();
        facts.enabled = false;
        let mut request = json!({"op":"nodeAt","x":1,"y":2});
        let original = request.clone();
        facts
            .augment(&mut request, RequestKind::Render, Some(&[]))
            .unwrap();
        assert_eq!(request, original);
        facts.limits.device = None;
        facts.limits.texture_dimension = None;
        assert_eq!(
            Value::Object(facts.limits.fields()),
            json!({"layerBytes":100,"pageBytes":200})
        );
    }

    #[test]
    fn owner_distinguishes_replacement_session_and_document() {
        let session = SessionId::new();
        let first = FrameOwner::new(session.clone(), 3);
        assert_eq!(first, FrameOwner::new(session.clone(), 3));
        assert_ne!(first, FrameOwner::new(session, 4));
        assert_ne!(first, FrameOwner::new(SessionId::new(), 3));
    }
}
