//! The text caret's blink for a focused page text control (issue
//! https://github.com/danbri/factoidal-core/issues/1578). Lean decides when the caret is shown
//! and when it changes next (`WebShell.caretBlink`, op `caretBlink`); this keeps the time of the
//! last input and asks Lean only when a change is due, so a field at rest wakes the frame loop
//! only for the blink frames, and for none after Lean's stop time.
use std::time::{Duration, Instant};

use serde_json::json;

use crate::{Result, query::EngineQuery};

pub struct Caret {
    since: Instant,
    /// The caret is drawn in the next frame (request field `caret`).
    pub shown: bool,
    /// When Lean's answer changes next; none: no change is due.
    next: Option<Instant>,
    entry: bool,
    window_key: bool,
}

impl Default for Caret {
    fn default() -> Self {
        Self {
            since: Instant::now(),
            shown: false,
            next: None,
            entry: false,
            window_key: true,
        }
    }
}

impl Caret {
    /// An input to the page or a change of focus: the caret shows at once and its blink starts
    /// again.
    pub fn restart(&mut self) {
        self.since = Instant::now();
        self.next = Some(self.since);
    }

    /// The window became, or stopped being, the key window.
    pub fn set_window_key(&mut self, key: bool) {
        if key != self.window_key {
            self.window_key = key;
            self.restart();
        }
    }

    /// Asks Lean when a change is due, with the fact `text_entry` (a text control of the page
    /// has the focus). Answers whether the caret's visibility changed (a frame is needed).
    pub fn update(
        &mut self,
        page: &mut impl EngineQuery,
        platform: &str,
        text_entry: bool,
    ) -> Result<bool> {
        if text_entry != self.entry {
            self.entry = text_entry;
            self.restart();
        }
        if !self.entry {
            self.next = None;
            return Ok(std::mem::take(&mut self.shown));
        }
        let now = Instant::now();
        if !self.next.is_some_and(|due| now >= due) {
            return Ok(false);
        }
        let elapsed = u64::try_from(now.duration_since(self.since).as_millis()).unwrap_or(u64::MAX);
        let answer = page.call(
            "",
            &json!({"op":"caretBlink","platform":platform,"elapsedMs":elapsed,
                "windowKey":self.window_key}),
            [1, 1],
        )?;
        let shown = answer["shown"] == true;
        self.next = answer["nextMs"]
            .as_u64()
            .map(|ms| self.since + Duration::from_millis(ms));
        let changed = shown != self.shown;
        self.shown = shown;
        Ok(changed)
    }

    /// The loop's wait, shortened to the next change of the caret.
    pub fn wait(&self, wait: Duration) -> Duration {
        match self.next {
            Some(due) if self.entry => wait.min(due.saturating_duration_since(Instant::now())),
            _ => wait,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    /// Lean's answers for macOS (`WebShell.caretBlink`): shown for 530 ms, then hidden.
    struct Engine(Vec<Value>);

    impl EngineQuery for Engine {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            self.0.push(request.clone());
            let elapsed = request["elapsedMs"].as_u64().unwrap_or(0);
            let phase = elapsed / 530;
            Ok(json!({"shown": phase % 2 == 0, "nextMs": (phase + 1) * 530}))
        }
    }

    #[test]
    fn caret_asks_lean_only_when_a_change_is_due() -> Result<()> {
        let mut engine = Engine(Vec::new());
        let mut caret = Caret::default();
        assert!(!caret.update(&mut engine, "mac", false)?);
        assert!(engine.0.is_empty(), "no text entry: no question to Lean");
        assert!(caret.update(&mut engine, "mac", true)?, "focus: the caret shows at once");
        assert!(caret.shown);
        assert!(!caret.update(&mut engine, "mac", true)?);
        assert_eq!(engine.0.len(), 1, "no change due: no question to Lean");
        assert!(caret.wait(Duration::from_secs(5)) <= Duration::from_millis(530));
        assert!(caret.update(&mut engine, "mac", false)?, "focus left: the caret goes");
        assert!(!caret.shown);
        assert_eq!(caret.wait(Duration::from_secs(5)), Duration::from_secs(5));
        Ok(())
    }
}
