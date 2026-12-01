//! AppKit's phased wheel samples. Lean owns the hint and the history decision.
use crate::{engine::Session, navigation, window::Event};
use serde_json::json;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const BEGINS: i32 = 1 | 32;
const ENDS: i32 = 8;
const CANCELS: i32 = 16;
const MOMENTUM: i32 = 0xff00;
const ENABLED: i32 = 1 << 16;

#[derive(Default)]
pub struct Trackpad {
    motion: Option<[i64; 2]>,
    pub hint: i64,
}

impl Trackpad {
    pub fn vertical(&mut self, delta: i32) {
        if let Some([_, y]) = &mut self.motion {
            *y = y.saturating_add(i64::from(delta));
        }
    }

    // A vertical batch can keep consuming phase-only events. Give the event
    // loop a turn when the horizontal motion or the visible hint can change.
    pub fn defer_phase(&mut self, event: &Event) -> bool {
        if event.b & MOMENTUM != 0 {
            return false;
        }
        if self.hint != 0
            || (event.b & ENABLED != 0
                && (event.a != 0 || self.motion.is_some_and(|[x, _]| x != 0)))
        {
            return true;
        }
        self.sample(event);
        false
    }

    fn sample(&mut self, event: &Event) -> Option<([i64; 2], bool)> {
        if event.b & MOMENTUM != 0 {
            return None;
        }
        if event.b & ENABLED == 0 || event.b & CANCELS != 0 {
            *self = Self::default();
            return None;
        }
        if event.b & BEGINS != 0 {
            self.motion = Some([0, 0]);
            self.hint = 0;
        }
        let motion = self.motion.as_mut()?;
        motion[0] = motion[0].saturating_add(i64::from(event.a));
        let sample = *motion;
        let ended = event.b & ENDS != 0;
        if ended {
            self.motion = None;
        }
        Some((sample, ended))
    }

    pub fn route(
        &mut self,
        page: &mut Session<'_>,
        browser: &navigation::Browser,
        event: &Event,
        scale: u32,
    ) -> Result<Option<navigation::Destination>> {
        let Some(([x, y], ended)) = self.sample(event) else {
            return Ok(None);
        };
        if x == 0 && self.hint == 0 {
            return Ok(None);
        }
        // Match the DOM sign and nearest CSS-pixel units used by the gesture op.
        let css = |delta: i64| (0.5 - delta as f64 / f64::from(scale.max(1))).floor() as i64;
        let reply = page.call(
            "",
            &json!({"op":"gesture","action":"wheel","dx":css(x),"dy":css(y),"ended":ended}),
            [1, 1],
        )?;
        self.hint = if ended {
            0
        } else {
            reply["hint"].as_i64().ok_or("missing Lean gesture hint")?
        };
        if reply["navigate"] != true {
            return Ok(None);
        }
        // Command identifiers from the existing View/History menu ABI.
        let command = match reply["direction"].as_str() {
            Some("back") => 6,
            Some("forward") => 7,
            _ => return Err("missing Lean history gesture direction".into()),
        };
        navigation::history_destination(browser.command(page, command)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::Engine;
    use std::path::Path;

    fn phase(x: i32, flags: i32) -> Event {
        Event {
            kind: 12,
            a: x,
            b: flags,
            ..Event::default()
        }
    }

    #[test]
    fn vertical_batch_preserves_the_first_horizontal_packet() {
        let mut trackpad = Trackpad::default();
        let mut queued = [
            phase(0, ENABLED | 1),
            Event {
                kind: 11,
                a: -8,
                ..Event::default()
            },
            phase(0, ENABLED | 4),
            Event {
                kind: 11,
                a: -7,
                ..Event::default()
            },
            phase(70, ENABLED | 4),
        ]
        .into_iter();
        let (motion, boundary) = crate::wheel_run(-5, || queued.next(), &mut trackpad);
        assert_eq!(motion, -20);
        assert_eq!(
            boundary.as_ref().map(|event| (event.kind, event.a)),
            Some((12, 70))
        );
        assert_eq!(trackpad.motion, Some([0, -15]));
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_trackpad_gestures_follow_lean_history() -> Result<()> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let first = "https://example.test/first";
        let second = "https://example.test/second";
        let mut browser = navigation::Browser::open(&mut page, first, Some(2))?;
        browser.committed(
            &mut page,
            second,
            navigation::Destination {
                url: second.to_owned(),
                page: None,
                profile_edit: None,
                history: None,
                initiator: first.to_owned(),
                post: None,
                local_file: None,
                prepared_page: None,
            },
        )?;
        let mut trackpad = Trackpad::default();

        let mut observe = |trackpad: &mut Trackpad, x, flags| {
            trackpad.route(&mut page, &browser, &phase(x, flags), 2)
        };
        assert!(observe(&mut trackpad, 400, 1)?.is_none());
        assert!(observe(&mut trackpad, 400, ENDS)?.is_none());
        assert_eq!(trackpad.hint, 0);

        // Momentum alone cannot start a gesture. A cancelled swipe clears its hint.
        assert!(observe(&mut trackpad, 400, ENABLED | 1 | (4 << 8))?.is_none());
        assert_eq!(trackpad.hint, 0);
        assert!(observe(&mut trackpad, 0, ENABLED | BEGINS)?.is_none());
        assert!(observe(&mut trackpad, 400, ENABLED | 4)?.is_none());
        assert!(trackpad.hint < 0);
        assert!(observe(&mut trackpad, 0, ENABLED | CANCELS)?.is_none());
        assert_eq!(trackpad.hint, 0);

        assert!(observe(&mut trackpad, 0, ENABLED | 1)?.is_none());
        trackpad.vertical(-450);
        assert!(observe(&mut trackpad, 400, ENABLED | ENDS)?.is_none());
        assert_eq!(trackpad.hint, 0);

        assert!(observe(&mut trackpad, 0, ENABLED | 1)?.is_none());
        assert!(observe(&mut trackpad, 400, ENABLED | 4)?.is_none());
        let back = observe(&mut trackpad, 0, ENABLED | ENDS)?.ok_or("swipe did not go back")?;
        assert_eq!(back.url, first);
        assert_eq!(trackpad.hint, 0);
        assert_eq!(browser.history.url.as_deref(), Some(second));
        browser.committed(&mut page, first, back)?;

        assert!(
            trackpad
                .route(&mut page, &browser, &phase(0, ENABLED | 1), 2)?
                .is_none()
        );
        assert!(
            trackpad
                .route(&mut page, &browser, &phase(-400, ENABLED | 4), 2)?
                .is_none()
        );
        assert!(trackpad.hint > 0);
        let forward = trackpad
            .route(&mut page, &browser, &phase(0, ENABLED | ENDS), 2)?
            .ok_or("swipe did not go forward")?;
        assert_eq!(forward.url, second);
        assert_eq!(trackpad.hint, 0);
        Ok(())
    }
}
