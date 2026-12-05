//! Raw platform input transport for the engine's first-presentation reducer.
//!
//! Lean chooses which input waits and which window lifecycle events bypass it.
//! The host keeps the original values and replays the returned order. The same
//! adapter is usable by UIKit and desktop hosts; it has no window dependency.

use std::collections::VecDeque;

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::Result;

/// The existing native event ABI, including the original queue timestamp.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
pub struct Event {
    pub kind: u32,
    pub a: i32,
    pub b: i32,
    pub time: u32,
    pub flags: u32,
}

#[derive(Deserialize, Serialize)]
struct QueuedEvent {
    event: Event,
}

#[derive(Deserialize)]
struct Reply {
    ready: Vec<QueuedEvent>,
    waiting: Vec<QueuedEvent>,
    refused: u64,
    diagnostics: Vec<Value>,
}

pub struct Admission {
    pub ready: VecDeque<Event>,
    pub refused: u64,
    pub diagnostics: Vec<Value>,
}

#[derive(Default)]
pub struct FirstFrameInput {
    waiting: Vec<QueuedEvent>,
}

impl FirstFrameInput {
    pub fn waiting(&self) -> bool {
        !self.waiting.is_empty()
    }

    /// Drain even an empty batch after the first successful presentation.
    /// The steady-state identity follows `WebGesture.beforeFirstFrame_presented`:
    /// with no waiting input, a presented window admits the batch unchanged.
    /// Before presentation, an empty batch leaves the already bounded waiting
    /// queue unchanged, so drawable retries need no engine call or queue copy.
    pub fn admit(
        &mut self,
        presented: bool,
        batch: Vec<Event>,
        query: impl FnOnce(&Value) -> Result<Value>,
    ) -> Result<Admission> {
        if (presented && self.waiting.is_empty()) || (!presented && batch.is_empty()) {
            return Ok(Admission {
                ready: batch.into(),
                refused: 0,
                diagnostics: Vec::new(),
            });
        }
        let request = json!({
            "op":"gesture", "action":"beforeFirstFrame", "presented":presented,
            "waiting":&self.waiting,
            "batch":batch.into_iter().map(|event| QueuedEvent { event }).collect::<Vec<_>>()
        });
        let reply: Reply = serde_json::from_value(query(&request)?)?;
        self.waiting = reply.waiting;
        Ok(Admission {
            ready: reply.ready.into_iter().map(|queued| queued.event).collect(),
            refused: reply.refused,
            diagnostics: reply.diagnostics,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn event(kind: u32, time: u32) -> Event {
        Event {
            kind,
            a: -7,
            b: 19,
            time,
            flags: 0x10203,
        }
    }

    #[test]
    fn presented_window_preserves_batch_without_an_engine_call() -> Result<()> {
        let batch = vec![event(2, 11), event(3, 12), event(4, 13)];
        let answer = FirstFrameInput::default().admit(true, batch.clone(), |_| {
            panic!("a presented window with no waiting input must not call the engine")
        })?;
        assert_eq!(answer.ready.into_iter().collect::<Vec<_>>(), batch);
        assert_eq!(answer.refused, 0);
        assert!(answer.diagnostics.is_empty());
        Ok(())
    }

    #[test]
    fn untouched_first_frame_input_and_empty_batch_drain() -> Result<()> {
        let mut input = FirstFrameInput::default();
        let held = vec![event(2, 10), event(3, 20), event(4, 30), event(14, 40)];
        let wire = serde_json::to_value(
            held.iter()
                .map(|event| QueuedEvent { event: *event })
                .collect::<Vec<_>>(),
        )?;
        let first = input.admit(false, held.clone(), |request| {
            assert_eq!(request["op"], "gesture");
            assert_eq!(request["action"], "beforeFirstFrame");
            assert_eq!(request["batch"], wire);
            assert_eq!(request["waiting"], json!([]));
            Ok(json!({"ready":[],"waiting":wire,"refused":0,"diagnostics":[]}))
        })?;
        assert!(first.ready.is_empty());
        assert!(input.waiting());

        let retry = input.admit(false, Vec::new(), |_| {
            panic!("retrying without a drawable or new input must not copy the held queue")
        })?;
        assert!(retry.ready.is_empty());
        assert_eq!(retry.refused, 0);
        assert!(retry.diagnostics.is_empty());
        assert!(input.waiting());

        let second = input.admit(
            false,
            vec![event(6, 50), event(1, 60), event(8, 70)],
            |request| {
                assert_eq!(request["waiting"], wire);
                Ok(json!({"ready":request["batch"],"waiting":wire,"refused":0,"diagnostics":[]}))
            },
        )?;
        assert_eq!(
            second
                .ready
                .iter()
                .map(|event| event.kind)
                .collect::<Vec<_>>(),
            [6, 1, 8]
        );
        assert!(input.waiting());

        let shown = input.admit(true, Vec::new(), |request| {
            assert_eq!(request["batch"], json!([]));
            assert_eq!(request["waiting"], wire);
            Ok(json!({"ready":wire,"waiting":[],"refused":0,"diagnostics":[]}))
        })?;
        assert_eq!(shown.ready.into_iter().collect::<Vec<_>>(), held);
        assert!(!input.waiting());
        Ok(())
    }

    #[test]
    fn engine_refusal_and_diagnostic_are_returned_unchanged() -> Result<()> {
        let diagnostics = json!([{"severity":"warning","message":"engine diagnostic"}]);
        let answer = FirstFrameInput::default().admit(false, vec![event(2, 10)], |_| {
            Ok(json!({"ready":[],"waiting":[],"refused":1,"diagnostics":diagnostics}))
        })?;
        assert_eq!(answer.refused, 1);
        assert_eq!(serde_json::to_value(answer.diagnostics)?, diagnostics);
        Ok(())
    }
}
