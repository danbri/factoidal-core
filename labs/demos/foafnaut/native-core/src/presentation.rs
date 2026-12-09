//! The host's monotonic clock and the engine's presentation receipts.
//!
//! Lean decides animation eligibility, wake times, sampled values and whether
//! a frame animates. A native host supplies elapsed time and retains the last
//! values when a turn deliberately omits them. The same contract serves HTML
//! CSS animations, mixed HTML/SVG and standalone SVG.

use std::time::Instant;

use serde_json::{Value, json};

use crate::Result;

/// Animation inputs for one frame. Retain the successfully presented sample
/// for hit testing: a later wall-clock sample can move the target away from
/// the pixels the user actually pressed.
#[derive(Clone, Default)]
pub struct AnimationFrame {
    pub timeline_ms: Option<u64>,
    pub animated: Option<Value>,
    pub animation_time: Option<u64>,
    pub animation_clicks: Vec<Value>,
}

impl AnimationFrame {
    pub fn fields(&self, request: &mut Value) {
        if let Some(now) = self.timeline_ms {
            request["timelineMs"] = json!(now);
        }
        if let Some(animated) = &self.animated {
            request["animated"] = animated.clone();
        }
        if let Some(now) = self.animation_time {
            request["animationTime"] = json!(now);
        }
        if !self.animation_clicks.is_empty() {
            request["animationClicks"] = json!(self.animation_clicks);
        }
    }
}

pub struct ScriptPresentation {
    origin: Instant,
    initial_clock: u64,
    pub clock: u64,
    pub next_wake: Option<u64>,
    animated: Option<Value>,
    initialized: bool,
    changed: bool,
    /// The last turn had `textEntry`: a text control of the page has the focus (issue 1578).
    pub text_entry: bool,
}

impl ScriptPresentation {
    pub fn new(turn: &Value) -> Result<Self> {
        let mut presentation = Self {
            origin: Instant::now(),
            initial_clock: 0,
            clock: 0,
            next_wake: None,
            animated: None,
            initialized: false,
            changed: false,
            text_entry: false,
        };
        presentation.observe(turn)?;
        presentation.initial_clock = presentation.clock;
        Ok(presentation)
    }

    /// Retain an omitted animation sample. `animated: []` explicitly clears
    /// one. A malformed receipt leaves the previous state intact.
    pub fn observe(&mut self, turn: &Value) -> Result<()> {
        let clock = turn["clock"].as_u64().ok_or("script answer has no clock")?;
        let next_wake = match turn.get("nextWake") {
            Some(Value::Null) => None,
            Some(value) => Some(value.as_u64().ok_or("invalid script wake time")?),
            None => return Err("script answer has no wake time".into()),
        };
        let animated = match turn.get("animated") {
            Some(value @ Value::Array(_)) => Some(value),
            Some(_) => return Err("script answer has invalid animated values".into()),
            None => None,
        };
        if let Some(animated) = animated
            && self.animated.as_ref() != Some(animated)
        {
            self.animated = Some(animated.clone());
            self.changed = true;
        }
        self.clock = clock;
        self.next_wake = next_wake;
        self.text_entry = turn.get("textEntry").is_some_and(Value::is_object);
        Ok(())
    }

    pub fn now(&self) -> u64 {
        self.initial_clock
            .saturating_add(u64::try_from(self.origin.elapsed().as_millis()).unwrap_or(u64::MAX))
    }

    pub fn initialized(&self) -> bool {
        self.initialized
    }

    /// Report the frame-time capability used by `frame_fields`. The engine
    /// may then keep a layout and sample compositor animations at frame time.
    /// The caller already has the start turn's commands, so no full replay is
    /// needed. A response must be observed before marking it initialized.
    pub fn request(&self, session: &Value, now: u64) -> Value {
        json!({"op":"scriptSession", "action":"presentation", "session":session,
            "ms":now.saturating_sub(self.clock), "full":false, "compositor":true})
    }

    pub fn presented(&mut self) {
        if !self.initialized {
            self.changed = true;
        }
        self.initialized = true;
    }

    pub fn take_changed(&mut self) -> bool {
        std::mem::take(&mut self.changed)
    }

    pub fn frame(&self, now: u64) -> AnimationFrame {
        AnimationFrame {
            timeline_ms: Some(now),
            animated: self.animated.clone(),
            ..AnimationFrame::default()
        }
    }

    pub fn frame_fields(&self, request: &mut Value, now: u64) {
        self.frame(now).fields(request);
    }
}

#[cfg(test)]
mod receipt_tests {
    use super::*;

    fn width_sample(value: &str) -> Value {
        json!([[7, "width", value, false]])
    }

    fn frame_values(presentation: &ScriptPresentation) -> Value {
        let mut frame = json!({});
        presentation.frame_fields(&mut frame, 100);
        frame
    }

    #[test]
    fn first_presentation_marks_one_frame_even_without_commands_or_samples() -> Result<()> {
        let mut presentation = ScriptPresentation::new(&json!({
            "clock":0, "nextWake":null
        }))?;
        assert!(!presentation.initialized());
        assert!(!presentation.take_changed());

        presentation.presented();
        assert!(presentation.initialized());
        assert!(presentation.take_changed());
        assert!(!presentation.take_changed());

        presentation.presented();
        assert!(!presentation.take_changed());
        Ok(())
    }

    #[test]
    fn no_op_turn_retains_omitted_or_identical_samples_without_redraw() -> Result<()> {
        let sample = width_sample("40px");
        let mut presentation = ScriptPresentation::new(&json!({
            "clock":10, "nextWake":26, "animated":sample
        }))?;
        presentation.presented();
        assert!(presentation.take_changed());

        // Lean may omit animated when it retains an earlier layout. Retain
        // that sample without replacing commands or forcing another frame.
        presentation.observe(&json!({"clock":26, "nextWake":42}))?;
        assert_eq!(presentation.clock, 26);
        assert_eq!(presentation.next_wake, Some(42));
        assert!(!presentation.take_changed());
        assert_eq!(frame_values(&presentation)["animated"], sample);

        presentation.observe(&json!({
            "clock":42, "nextWake":58, "animated":sample
        }))?;
        presentation.presented();
        assert!(!presentation.take_changed());
        assert_eq!(frame_values(&presentation)["animated"], sample);
        Ok(())
    }

    #[test]
    fn layout_animation_and_explicit_clear_redraw_without_dom_commands() -> Result<()> {
        let mut presentation = ScriptPresentation::new(&json!({
            "clock":0, "nextWake":16, "animated":width_sample("40px")
        }))?;
        presentation.presented();
        presentation.take_changed();

        // A layout animation can change its sample while its DOM command
        // stream does not change. Production's dirty gate must see it.
        let next = json!({
            "clock":16, "nextWake":32, "animated":width_sample("41.6px")
        });
        assert!(next.get("commands").is_none());
        presentation.observe(&next)?;
        assert!(presentation.take_changed());
        assert_eq!(
            frame_values(&presentation)["animated"],
            width_sample("41.6px")
        );
        assert!(!presentation.take_changed());

        // Finishing with no fill must remove the last animation override.
        presentation.observe(&json!({"clock":32, "nextWake":null, "animated":[]}))?;
        assert!(presentation.take_changed());
        assert_eq!(presentation.next_wake, None);
        assert_eq!(frame_values(&presentation)["animated"], json!([]));

        presentation.observe(&json!({"clock":48, "nextWake":null}))?;
        assert!(!presentation.take_changed());
        assert_eq!(frame_values(&presentation)["animated"], json!([]));
        Ok(())
    }

    #[test]
    fn malformed_receipts_preserve_clock_wake_sample_and_initialization() -> Result<()> {
        let mut presentation = ScriptPresentation::new(&json!({
            "clock":9, "nextWake":25, "animated":width_sample("40px")
        }))?;
        presentation.presented();
        presentation.take_changed();
        let expected_frame = frame_values(&presentation);
        for invalid in [
            json!({"nextWake":30}),
            json!({"clock":-1, "nextWake":30}),
            json!({"clock":12}),
            json!({"clock":12, "nextWake":"soon"}),
            json!({"clock":12, "nextWake":30, "animated":null}),
            json!({"clock":12, "nextWake":30, "animated":"40px"}),
        ] {
            assert!(presentation.observe(&invalid).is_err(), "{invalid}");
            assert_eq!(presentation.clock, 9, "{invalid}");
            assert_eq!(presentation.next_wake, Some(25), "{invalid}");
            assert!(presentation.initialized(), "{invalid}");
            assert_eq!(frame_values(&presentation), expected_frame, "{invalid}");
            assert!(!presentation.take_changed(), "{invalid}");
        }
        Ok(())
    }

    #[test]
    fn presentation_request_uses_saturating_delta_without_full_command_replay() -> Result<()> {
        let presentation = ScriptPresentation::new(&json!({
            "clock":40, "nextWake":56
        }))?;
        let request = presentation.request(&json!(7), 53);
        assert_eq!(
            request,
            json!({
                "op":"scriptSession", "action":"presentation", "session":7,
                "ms":13, "full":false, "compositor":true
            })
        );
        assert_eq!(presentation.request(&json!(7), 39)["ms"], json!(0));
        assert_eq!(frame_values(&presentation)["timelineMs"], json!(100));
        assert!(frame_values(&presentation).get("animated").is_none());
        Ok(())
    }

    #[test]
    fn shown_frame_keeps_its_sample_after_new_turns_and_animation_clear() -> Result<()> {
        let mut presentation = ScriptPresentation::new(&json!({
            "clock":0, "nextWake":16, "animated":width_sample("40px")
        }))?;
        let mut shown = presentation.frame(100);
        shown.animation_time = Some(90);
        shown.animation_clicks = vec![json!([80, 12, 13])];
        let expected = json!({
            "op":"nodeAt", "x":12, "y":13, "timelineMs":100,
            "animated":width_sample("40px"), "animationTime":90,
            "animationClicks":[[80,12,13]]
        });

        presentation.observe(&json!({
            "clock":16, "nextWake":32, "animated":width_sample("140px")
        }))?;
        let mut later = json!({});
        presentation.frame(200).fields(&mut later);
        assert_eq!(later["timelineMs"], json!(200));
        assert_eq!(later["animated"], width_sample("140px"));

        presentation.observe(&json!({"clock":32, "nextWake":null, "animated":[]}))?;
        let mut cleared = json!({});
        presentation.frame(300).fields(&mut cleared);
        assert_eq!(cleared["animated"], json!([]));

        // Hit testing must replay the sample actually shown, even after an
        // intervening turn changed or cleared the current animated values.
        let mut hit = json!({"op":"nodeAt", "x":12, "y":13});
        shown.fields(&mut hit);
        assert_eq!(hit, expected);
        Ok(())
    }
}
