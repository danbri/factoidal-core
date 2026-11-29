use serde::Deserialize;
use serde_json::{Value, json};

use crate::engine::Session;
use crate::window::{Event, Window};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct History {
    history: Value,
    pub url: Option<String>,
    can_back: bool,
    can_forward: bool,
}

pub struct Destination {
    pub url: String,
    pub history: Option<History>,
}

pub struct Browser {
    history: History,
    links: Value,
    viewport: [u32; 2],
    press: Option<(i32, i32, Value)>,
}

impl Browser {
    pub fn open(page: &mut Session<'_>, url: &str, window: &Window) -> Result<Self> {
        let empty = json!({"entries":[],"index":0});
        let history = push(page, &empty, url)?;
        window.set_history(history.can_back, history.can_forward);
        Ok(Self {
            history,
            links: Value::Null,
            viewport: [0, 0],
            press: None,
        })
    }

    pub fn shown(&mut self, links: Value, size: [u32; 2]) {
        self.links = links;
        self.viewport = size;
    }

    pub fn committed(
        &mut self,
        page: &mut Session<'_>,
        url: &str,
        destination: Destination,
        window: &Window,
    ) -> Result<()> {
        self.history = match destination.history {
            Some(history) => history,
            None => push(page, &self.history.history, url)?,
        };
        window.set_history(self.history.can_back, self.history.can_forward);
        self.links = Value::Null;
        self.press = None;
        Ok(())
    }

    pub fn input(
        &mut self,
        page: &mut Session<'_>,
        base_url: &str,
        event: &Event,
    ) -> Result<Option<Destination>> {
        if let Some(code) = command_for(page, event)? {
            let answer = page.call("", &json!({
                "op":"command","command":code,"history":self.history.history,"textScalePercent":100
            }), [1, 1])?;
            if matches!(answer["action"].as_str(), Some("back" | "forward")) {
                let history: History = serde_json::from_value(answer)?;
                if let Some(url) = history.url.clone() {
                    return Ok(Some(Destination {
                        url,
                        history: Some(history),
                    }));
                }
            }
            return Ok(None);
        }
        if event.kind == 14 {
            self.press = None;
        }
        if !self.links.is_array() || (event.flags >> 16) & 3 != 0 {
            return Ok(None);
        }
        if event.kind == 2 {
            let target = page.hit(&self.links, self.viewport, event.a, event.b)?;
            self.press = target["href"]
                .is_string()
                .then_some((event.a, event.b, target));
            return Ok(None);
        }
        if event.kind != 4 {
            return Ok(None);
        }
        let Some((x, y, pressed)) = self.press.take() else {
            return Ok(None);
        };
        let click = page.call(
            "",
            &json!({
                "op":"pointerUp","selection":[x,y,event.a,event.b],"clicks":(event.flags >> 8) & 255
            }),
            [1, 1],
        )?;
        if click["action"] != "click"
            || pressed != page.hit(&self.links, self.viewport, event.a, event.b)?
        {
            return Ok(None);
        }
        let platform = if cfg!(target_os = "macos") {
            "mac"
        } else {
            "other"
        };
        let gesture = page.call(
            "",
            &json!({
                "op":"linkGesture","platform":platform,"button":0,"modifiers":event.flags & 15
            }),
            [1, 1],
        )?;
        if gesture["gesture"] != "follow" {
            return Ok(None);
        }
        let route = page.call(
            "",
            &json!({
                "op":"shellRoute","origin":"","base":base_url,"href":pressed["href"],"files":false
            }),
            [1, 1],
        )?;
        Ok(route["url"]
            .as_str()
            .filter(|_| route["route"] == "navigate")
            .map(|url| Destination {
                url: url.to_owned(),
                history: None,
            }))
    }
}

fn push(page: &mut Session<'_>, history: &Value, url: &str) -> Result<History> {
    let result = page.call(
        "",
        &json!({"op":"historyPush","history":history,"url":url}),
        [1, 1],
    )?;
    Ok(serde_json::from_value(result)?)
}

fn command_for(page: &mut Session<'_>, event: &Event) -> Result<Option<u64>> {
    if event.kind == 10 {
        return Ok(u64::try_from(event.a).ok());
    }
    if !cfg!(target_os = "linux") || event.kind != 16 {
        return Ok(None);
    }
    // SDL supplies a platform key code. Lean's key table assigns its command.
    let key = match event.a {
        1_073_741_904 => "ArrowLeft",
        1_073_741_903 => "ArrowRight",
        _ => return Ok(None),
    };
    let modifier = [(1, "shift"), (8, "control"), (4, "alt"), (2, "command")]
        .into_iter()
        .filter_map(|(mask, token)| (event.b & mask != 0).then_some(token))
        .collect::<Vec<_>>()
        .join("+");
    let answer = page.call(
        "",
        &json!({
            "op":"keyCommand","platform":"other","modifier":modifier,"key":key
        }),
        [1, 1],
    )?;
    Ok(answer["command"].as_u64())
}
