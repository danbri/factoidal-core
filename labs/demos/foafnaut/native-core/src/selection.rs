//! Per-tab input samples. Lean chooses the range and produces its pixels and text.
use crate::{input::Event, query::EngineQuery};
use serde_json::{Value, json};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub enum Edit {
    SelectAll,
    Copy,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Point {
    x: i32,
    y: i32,
    scroll: u64,
}

impl Point {
    fn at(event: &Event, scroll: u64) -> Self {
        Self {
            x: event.a,
            y: event.b,
            scroll,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Selection {
    All,
    Span {
        anchor: Point,
        focus: Point,
        clicks: u32,
    },
}

impl Selection {
    pub fn fields(self, request: &mut Value) {
        match self {
            Self::All => request["selection"] = json!("all"),
            Self::Span {
                anchor,
                focus,
                clicks,
            } => {
                request["selection"] = json!([anchor.x, anchor.y, focus.x, focus.y]);
                request["selectionScroll"] = json!([anchor.scroll, focus.scroll]);
                request["selectionClicks"] = json!(clicks);
            }
        }
    }
}

#[derive(Default)]
pub struct State {
    pub selected: Option<Selection>,
    press: Option<(Point, u32)>,
}

impl State {
    pub fn dragging(&self) -> bool {
        self.press.is_some()
    }

    pub fn cancel(&mut self) -> bool {
        self.press.take().is_some() && self.selected.take().is_some()
    }

    pub fn select_all(&mut self) {
        self.press = None;
        self.selected = Some(Selection::All);
    }

    pub fn pointer(
        &mut self,
        page: &mut impl EngineQuery,
        event: &Event,
        scroll: u64,
        width: u32,
        backing_scale: u32,
    ) -> Result<bool> {
        let previous = self.selected;
        if event.kind == 14 {
            return Ok(self.cancel());
        }
        let primary = (event.flags >> 16) & 3 == 0;
        let focus = Point::at(event, scroll);
        if event.kind == 2 {
            if !primary || event.a < 0 || event.b < 0 {
                return Ok(false);
            }
            let clicks = (event.flags >> 8) & 255;
            self.press = Some((focus, clicks));
            self.selected = None;
            if clicks <= 1 {
                return Ok(previous.is_some());
            }
        } else if event.kind != 3 && (event.kind != 4 || !primary) {
            return Ok(false);
        }

        let Some((anchor, clicks)) = self.press else {
            return Ok(false);
        };
        if event.kind == 4 {
            self.press = None;
        }
        // A stationary single click has no range. For all other gestures the
        // existing engine answer chooses between link activation and selection.
        if clicks <= 1 && focus.x == anchor.x && focus.y == anchor.y {
            self.selected = None;
            return Ok(self.selected != previous);
        }
        let reply = page.call(
            "",
            &json!({"op":"pointerUp","selection":[anchor.x,anchor.y,focus.x,focus.y],"clicks":clicks}),
            [1, 1],
        )?;
        self.selected = None;
        if reply["action"] == "select" {
            // The runner's full chrome stays fixed at a given width and scale.
            let admitted =
                matches!(previous, Some(Selection::Span { anchor: old, .. }) if old == anchor);
            if admitted || point_below_chrome(page, width, backing_scale, anchor)? {
                self.selected = Some(Selection::Span {
                    anchor,
                    focus,
                    clicks,
                });
            }
        }
        Ok(self.selected != previous)
    }
}

fn point_below_chrome(
    page: &mut impl EngineQuery,
    width: u32,
    backing_scale: u32,
    point: Point,
) -> Result<bool> {
    let chrome = page.call(
        "",
        &json!({"op":"shellInfo","shell":{"scale":backing_scale},"width":width}),
        [1, 1],
    )?;
    let top = chrome["full"]
        .as_u64()
        .ok_or("missing Lean chrome height")?;
    Ok(u64::try_from(point.y)? >= top)
}
