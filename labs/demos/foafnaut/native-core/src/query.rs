//! The browser controller's engine interface, independent of static or dynamic linkage.
//!
//! Each implementation owns its session and transports the same JSON operations.
//! Navigation, hit testing, editing and history decisions stay in the engine.

use serde_json::{Value, json};

use crate::{Result, Session};

pub trait EngineQuery {
    fn call(&mut self, html: &str, request: &Value, size: [u32; 2]) -> Result<Value>;

    fn native_link_hit(&mut self, frame: u64, x: i32, y: i32) -> Result<Value> {
        self.call(
            "",
            &json!({"op":"nativeLinkHit","frame":frame,"x":x,"y":y}),
            [1, 1],
        )
    }
}

impl EngineQuery for Session<'_> {
    fn call(&mut self, html: &str, request: &Value, size: [u32; 2]) -> Result<Value> {
        Session::call(self, html, request, size)
    }
}
