//! A complete engine frame and the receipt of the last image actually shown.

use bubblepop_native_core::frame_packet::{decode_packet, scene_from_frame};
use bubblepop_native_core::render::FrameOwner;
use bubblepop_native_core::{Result, Scene};
use serde_json::Value;

use crate::layers::CompositeFrame;

#[derive(Clone, Debug)]
pub enum Payload {
    Plain(Scene),
    Composite(CompositeFrame),
}

/// Browser metadata remains unchanged beside the renderer-only payload. This
/// owns the header and GPU data, not the whole packet: extra section indices in
/// the header still refer to the original packet. A caller needing layout must
/// inspect/decode those borrowed sections before releasing the packet (for
/// example inside the core session's `with_frame` callback). Ordinary browser
/// rendering uses native hit tokens and does not copy those layout sections.
#[derive(Clone, Debug)]
pub struct Frame {
    pub header: Value,
    pub payload: Payload,
}

pub struct FrameResult {
    /// The answer of this attempt. A NoDrawable result must not replace the
    /// host's displayed link, shell or animation receipts.
    pub header: Value,
    pub outcome: crate::gpu::CompositeOutcome,
}

impl Frame {
    pub fn decode(packet: &[u8]) -> Result<Self> {
        let (header, sections) = decode_packet(packet)?;
        Self::from_sections(header, &sections)
    }

    /// The caller may inspect extra sections while its packet remains alive;
    /// this materialises only the GPU payload and retains the unchanged header.
    pub fn from_sections(header: Value, sections: &[&[u8]]) -> Result<Self> {
        // A present compositor discriminator owns this decode, including an
        // unsupported version: it is a typed refusal for the one plain retry.
        // A broken packet envelope still fails earlier without a fallback.
        let payload = if header.get("compositeAbi").is_some() {
            Payload::Composite(CompositeFrame::decode(&header, sections)?)
        } else {
            let scene = scene_from_frame(&header, sections)?;
            if scene.data.is_empty() {
                return Err("native engine returned no scene data".into());
            }
            Payload::Plain(scene)
        };
        Ok(Self { header, payload })
    }
}

enum RetainedPayload {
    Plain {
        buffers_valid: bool,
    },
    Composite(CompositeFrame),
    /// Its shader text was replaced before a new image was successfully shown.
    UnavailableComposite,
}

fn same_picture(shown: &CompositeFrame, frame: &CompositeFrame) -> bool {
    [shown.width, shown.height] == [frame.width, frame.height]
        && shown.clear.map(f64::to_bits) == frame.clear.map(f64::to_bits)
        && shown.shader_version == frame.shader_version
        && shown.ops.len() == frame.ops.len()
        && shown
            .ops
            .iter()
            .zip(&frame.ops)
            .all(|(a, b)| a.words == b.words)
}

/// `compositeSame` compares generated engine answers, which can include a frame
/// whose drawable was unavailable. Only this receipt proves that its ops were
/// actually presented on the current owner/target. It never counts an attempt.
#[derive(Default)]
pub(crate) struct PresentationReceipt {
    owner: Option<FrameOwner>,
    valid: bool,
    replay: Option<RetainedPayload>,
}

impl PresentationReceipt {
    /// True means all old owner resources must be retired before advertising
    /// cache feedback. Session IDs are stable lifetime tokens, not raw handles.
    pub fn bind(&mut self, owner: FrameOwner) -> bool {
        if self.owner.as_ref() == Some(&owner) {
            return false;
        }
        self.owner = Some(owner);
        self.invalidate();
        self.replay = None;
        true
    }

    pub fn invalidate(&mut self) {
        self.valid = false;
    }

    pub fn replacing_shaders(&mut self) {
        self.invalidate();
        if matches!(&self.replay, Some(RetainedPayload::Composite(_))) {
            self.replay = Some(RetainedPayload::UnavailableComposite);
        }
    }

    pub fn can_skip(
        &self,
        frame: &CompositeFrame,
        target_valid: bool,
        held: impl Fn(u32) -> bool,
    ) -> bool {
        self.owner.is_some()
            && target_valid
            && frame.same
            && frame.rasters.is_empty()
            && frame.pixel_updates.is_empty()
            && frame.canvas_draws.is_empty()
            && frame.release.is_empty()
            && frame.ops.iter().all(|op| held(op.raster))
            && self.valid
            && matches!(&self.replay, Some(RetainedPayload::Composite(shown)) if same_picture(shown, frame))
    }

    pub fn presented(&mut self, frame: &CompositeFrame) {
        self.replay = Some(RetainedPayload::Composite(frame.retained()));
        self.valid = true;
    }

    /// A plain attempt may overwrite the retained buffers before acquisition.
    /// It does not change the kind of the last successful picture.
    pub fn uploading_plain(&mut self) {
        if let Some(RetainedPayload::Plain { buffers_valid }) = &mut self.replay {
            *buffers_valid = false;
        }
    }

    pub fn presented_plain(&mut self) {
        self.invalidate();
        self.replay = Some(RetainedPayload::Plain {
            buffers_valid: true,
        });
    }

    pub fn plain_replayable(&self) -> bool {
        matches!(
            &self.replay,
            Some(RetainedPayload::Plain {
                buffers_valid: true
            })
        )
    }

    pub fn take_composite_replay(&mut self) -> Option<CompositeFrame> {
        match self.replay.take() {
            Some(RetainedPayload::Composite(frame)) => Some(frame),
            other => {
                self.replay = other;
                None
            }
        }
    }

    /// A failed redraw keeps the last successful payload kind, even when its
    /// released textures mean that it cannot currently be reconstructed.
    pub fn restore_composite_replay(&mut self, frame: CompositeFrame) {
        if self.replay.is_none() {
            self.replay = Some(RetainedPayload::Composite(frame));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layers;
    use bubblepop_native_core::SessionId;
    use serde_json::json;

    fn composite(x: f32) -> CompositeFrame {
        let words = [
            1,
            7,
            1.0f32.to_bits(),
            0,
            0,
            1.0f32.to_bits(),
            x.to_bits(),
            0,
            1.0f32.to_bits(),
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ];
        CompositeFrame {
            width: 100,
            height: 80,
            clear: [1.0; 4],
            rasters: vec![],
            pixel_updates: vec![],
            canvas_draws: vec![],
            canvas_images: vec![],
            canvas_shader_version: 0,
            canvas_wgsl: None,
            page_gpu_canvases: Vec::new(),
            page_gpu_wgsl: None,
            release: vec![],
            ops: vec![layers::CompositeOp {
                raster: 7,
                affine: [1.0, 0.0, 0.0, 1.0, x, 0.0],
                opacity: 1.0,
                scissor: None,
                slice: 0,
                words,
            }],
            same: true,
            shader_version: 2,
            shaders: None,
            raster_shaders: Vec::new(),
        }
    }

    #[test]
    fn generated_same_after_a_missed_drawable_still_requires_presentation() {
        let mut receipt = PresentationReceipt::default();
        receipt.bind(FrameOwner::new(SessionId::new(), 0));
        let first = composite(0.0);
        assert!(!receipt.can_skip(&first, true, |_| true));
        receipt.presented(&first);
        assert!(receipt.can_skip(&first, true, |_| true));
        // The next answer moves an already held raster, but no drawable is
        // available. A repeated generated answer may say Same; it was not shown.
        let moved = composite(10.0);
        assert!(!receipt.can_skip(&moved, true, |_| true));
        assert!(!receipt.can_skip(&moved, true, |_| true));
        receipt.presented(&moved);
        assert!(receipt.can_skip(&moved, true, |_| true));
    }

    #[test]
    fn owner_target_plain_shader_and_raster_changes_retire_same() {
        let session = SessionId::new();
        let mut receipt = PresentationReceipt::default();
        let owner = FrameOwner::new(session.clone(), 1);
        assert!(receipt.bind(owner.clone()));
        let frame = composite(0.0);
        receipt.presented(&frame);
        assert!(!receipt.bind(owner));
        assert!(receipt.can_skip(&frame, true, |_| true));
        assert!(!receipt.can_skip(&frame, false, |_| true));
        assert!(!receipt.can_skip(&frame, true, |_| false));
        let mut changed = frame.clone();
        changed.shader_version += 1;
        assert!(!receipt.can_skip(&changed, true, |_| true));
        changed = frame.clone();
        changed.clear[0] = 0.0;
        assert!(!receipt.can_skip(&changed, true, |_| true));
        // Exact wire words include signed zero; no approximate float compare.
        assert!(!receipt.can_skip(&composite(-0.0), true, |_| true));
        receipt.invalidate(); // a plain frame or lost/reconfigured surface
        assert!(!receipt.can_skip(&frame, true, |_| true));
        receipt.presented(&frame);
        assert!(receipt.bind(FrameOwner::new(session, 2)));
        assert!(!receipt.can_skip(&frame, true, |_| true));
        receipt.presented(&frame);
        assert!(receipt.bind(FrameOwner::new(SessionId::new(), 2)));
        assert!(!receipt.can_skip(&frame, true, |_| true));
    }

    #[test]
    fn composite_retains_browser_header_and_extra_indexed_sections() {
        let header = json!({"compositeAbi":"lean-composite-v1","width":100,"height":80,
            "clear":[1,1,1,1],"rasters":[],"release":[],"compositeOps":0,
            "compositeSection":1,"compositeSame":false,"shaderVersion":2,
            "layout":{"section":2,"strings":3},"nativeLinkFrame":31,
            "scrollPosition":17,"nativeAnimation":true,"nativeSplash":false,
            "diagnostics":[{"message":"kept"}],"nextZoomUnit":200});
        let sections: &[&[u8]] = &[b"unused", b"", &[0; 8], "é".as_bytes()];
        let frame = Frame::from_sections(header.clone(), sections).unwrap();
        assert_eq!(frame.header, header);
        assert!(matches!(frame.payload, Payload::Composite(_)));
        assert_eq!(
            sections[frame.header["layout"]["section"].as_u64().unwrap() as usize],
            &[0; 8]
        );
        assert_eq!(
            sections[frame.header["layout"]["strings"].as_u64().unwrap() as usize],
            "é".as_bytes()
        );
        let mut bad = header;
        bad["compositeAbi"] = json!("lean-composite-future");
        assert!(
            Frame::from_sections(bad.clone(), sections)
                .unwrap_err()
                .downcast_ref::<layers::FrameRefusal>()
                .is_some()
        );
        bad["compositeAbi"] = json!("lean-composite-v1");
        bad["compositeSection"] = json!(4);
        let error = Frame::from_sections(bad, sections).unwrap_err();
        assert!(error.downcast_ref::<layers::FrameRefusal>().is_some());
    }

    #[test]
    fn replay_never_substitutes_an_older_plain_picture_for_a_composite() {
        let mut receipt = PresentationReceipt::default();
        receipt.bind(FrameOwner::new(SessionId::new(), 0));
        receipt.presented_plain();
        assert!(receipt.plain_replayable());
        let frame = composite(4.0);
        receipt.presented(&frame);
        receipt.uploading_plain(); // that attempted plain frame gets no drawable
        assert!(!receipt.plain_replayable());
        let retained = receipt.take_composite_replay().unwrap();
        assert_eq!(retained.ops[0].words, frame.ops[0].words);
        assert!(retained.rasters.is_empty() && retained.shaders.is_none());
        receipt.restore_composite_replay(retained); // redraw failed: keep its kind
        assert!(!receipt.plain_replayable());
        assert!(!receipt.can_skip(&frame, true, |_| false));
        receipt.replacing_shaders();
        assert!(!receipt.plain_replayable());
        assert!(receipt.take_composite_replay().is_none());
        receipt.presented_plain();
        receipt.uploading_plain(); // failed buffer replacement is not replayable
        assert!(!receipt.plain_replayable());
        assert!(receipt.take_composite_replay().is_none());
    }

    #[test]
    fn same_version_with_changed_shader_text_cannot_replay_the_old_picture() {
        let held = layers::Shaders {
            version: 2,
            raster: "raster".into(),
            raster_grouped: "grouped".into(),
            composite: "composite".into(),
        };
        let mut receipt = PresentationReceipt::default();
        receipt.bind(FrameOwner::new(SessionId::new(), 0));
        let mut frame = composite(0.0);
        frame.shaders = Some(held.clone());
        assert!(!frame.changes_shaders(Some(&held)));
        for field in 0..3 {
            receipt.presented(&frame);
            let mut changed = frame.clone();
            let texts = changed.shaders.as_mut().unwrap();
            match field {
                0 => texts.raster.push('!'),
                1 => texts.raster_grouped.push('!'),
                _ => texts.composite.push('!'),
            }
            assert_eq!(texts.version, held.version);
            assert!(changed.changes_shaders(Some(&held)));
            receipt.replacing_shaders();
            assert!(!receipt.can_skip(&changed, true, |_| true));
            assert!(!receipt.plain_replayable());
            assert!(receipt.take_composite_replay().is_none());
        }
    }
}
