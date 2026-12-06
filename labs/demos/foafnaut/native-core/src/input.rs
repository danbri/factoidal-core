//! Raw platform input transport for the engine's first-presentation reducer.
//!
//! Lean chooses which input waits and which window lifecycle events bypass it.
//! The host keeps the original values and replays the returned order. The same
//! adapter is usable by UIKit and desktop hosts; it has no window dependency.

use std::collections::VecDeque;

use serde::{Deserialize, Serialize, de::DeserializeOwned};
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
struct QueuedEvent<E> {
    event: E,
}

#[derive(Deserialize)]
struct Reply<E> {
    ready: Vec<QueuedEvent<E>>,
    waiting: Vec<QueuedEvent<E>>,
    refused: u64,
    diagnostics: Vec<Value>,
}

pub struct Admission<E = Event> {
    pub ready: VecDeque<E>,
    pub refused: u64,
    pub diagnostics: Vec<Value>,
}

pub struct FirstFrameInput<E = Event> {
    waiting: Vec<QueuedEvent<E>>,
}

impl<E> Default for FirstFrameInput<E> {
    fn default() -> Self {
        Self {
            waiting: Vec::new(),
        }
    }
}

impl<E> FirstFrameInput<E> {
    pub fn waiting(&self) -> bool {
        !self.waiting.is_empty()
    }

    /// Drain even an empty batch after the first successful presentation.
    /// The steady-state identity follows `WebGesture.beforeFirstFrame_presented`:
    /// with no waiting input, a presented window admits the batch unchanged.
    /// Before presentation, an empty batch leaves the already bounded waiting
    /// queue unchanged, so drawable retries need no engine call or queue copy.
    /// The serialized event must expose a numeric `kind` for the reducer.
    pub fn admit(
        &mut self,
        presented: bool,
        batch: Vec<E>,
        query: impl FnOnce(&Value) -> Result<Value>,
    ) -> Result<Admission<E>>
    where
        E: Serialize + DeserializeOwned,
    {
        if (presented && self.waiting.is_empty()) || (!presented && batch.is_empty()) {
            return Ok(Admission {
                ready: batch.into(),
                refused: 0,
                diagnostics: Vec::new(),
            });
        }
        let mut request = json!({
            "op":"gesture", "action":"beforeFirstFrame", "presented":presented
        });
        request["waiting"] = serde_json::to_value(&self.waiting)?;
        request["batch"] = serde_json::to_value(
            batch
                .into_iter()
                .map(|event| QueuedEvent { event })
                .collect::<Vec<_>>(),
        )?;
        let reply: Reply<E> = serde_json::from_value(query(&request)?)?;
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

    #[test]
    fn touch_payloads_keep_their_original_actions_timestamps_and_extra_fields() -> Result<()> {
        #[derive(Debug, Deserialize, Serialize)]
        struct TouchInput {
            kind: u32,
            flags: u32,
            actions: Value,
            timestamp: f64,
            #[serde(flatten)]
            extra: serde_json::Map<String, Value>,
        }

        let position = json!({"type":"pointerMove","origin":"viewport","x":46,"y":73});
        let mut expected = Vec::new();
        let mut events = Vec::new();
        for (kind, phase, timestamp, actions) in [
            (
                2,
                "down",
                10_001.000_000_000_004,
                json!([position, {"type":"pointerDown","button":0}]),
            ),
            (3, "move", 10_001.123_456_789_012, json!([position])),
            (
                4,
                "up",
                10_001.345_678_901_234,
                json!([position, {"type":"pointerUp","button":0}]),
            ),
            (
                14,
                "cancel",
                10_001.456_789_012_345,
                json!([{"type":"pointerCancel"}]),
            ),
        ] {
            let payload = json!({
                "kind":kind, "flags":0, "phase":phase, "timestamp":timestamp, "scale":2.75,
                "point":{"x":46.25,"y":72.625},
                "actions":[{"type":"pointer","id":"touch1","parameters":{"pointerType":"touch"},"actions":actions}]
            });
            events.push(serde_json::from_value::<TouchInput>(payload.clone())?);
            expected.push(json!({"event":payload}));
        }

        let mut input = FirstFrameInput::default();
        let held = input.admit(false, events, |request| {
            assert_eq!(
                *request,
                json!({"op":"gesture","action":"beforeFirstFrame","presented":false,"batch":expected,"waiting":[]}),
            );
            let reply = json!({"ready":[],"waiting":expected,"refused":0,"diagnostics":[]});
            Ok(serde_json::from_str(&serde_json::to_string(&reply)?)?)
        })?;
        assert!(held.ready.is_empty());
        let retry = input.admit(false, Vec::new(), |_| panic!("drawable retry queried Lean"))?;
        assert!(retry.ready.is_empty());
        assert!(input.waiting());

        let shown = input.admit(true, Vec::new(), |request| {
            assert_eq!(
                *request,
                json!({"op":"gesture","action":"beforeFirstFrame","presented":true,"batch":[],"waiting":expected}),
            );
            Ok(json!({"ready":expected,"waiting":[],"refused":0,"diagnostics":[]}))
        })?;
        assert!(!input.waiting());
        assert_eq!(shown.ready.len(), expected.len());
        for (replayed, original) in shown.ready.iter().zip(&expected) {
            assert_eq!(
                replayed.timestamp.to_bits(),
                original["event"]["timestamp"].as_f64().unwrap().to_bits()
            );
            assert_eq!(serde_json::to_value(replayed)?, original["event"]);
        }
        let next = input.admit(true, shown.ready.into(), |_| {
            panic!("steady state queried Lean")
        })?;
        assert_eq!(next.ready.len(), expected.len());
        let empty = input.admit(true, Vec::new(), |_| panic!("second drain queried Lean"))?;
        assert!(empty.ready.is_empty());
        Ok(())
    }
}
