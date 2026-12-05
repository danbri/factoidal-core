//! A real deferred image must update the input session's layout reads as well
//! as the renderer's scene. This uses the built-in WebDriver element commands;
//! it adds no author script and opens no WebDriver or image network socket.

use super::*;
use crate::{Tab, page_scripting, start_default_input_session};

const IMAGE_PAGE: &str = concat!(
    "<!doctype html><style>body{margin:0}",
    "img{display:block;width:25%;height:auto;margin:0;padding:0;border:0}",
    "input{display:block;width:80px;height:20px;margin:0;padding:0;border:0}</style>",
    "<img id=picture alt='image pending' src='https://example.test/picture.png'>",
    "<input id=editor>",
);
const IMAGE_URL: &str = "https://example.test/late-image-input";
const IMAGE_DATA: &str = "data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAIAAACQd1PeAAAADElEQVR4nGNQCFgAAAGkARElzLOcAAAAAElFTkSuQmCC";
const DRIVER_PORT: u16 = 9475;

#[derive(Debug, Clone, Copy, PartialEq)]
struct Rect {
    x: f64,
    y: f64,
    width: f64,
    height: f64,
}

impl Rect {
    fn from_driver(value: &Value) -> Result<Self> {
        Ok(Self {
            x: value["x"].as_f64().ok_or("missing WebDriver rect x")?,
            y: value["y"].as_f64().ok_or("missing WebDriver rect y")?,
            width: value["width"]
                .as_f64()
                .ok_or("missing WebDriver rect width")?,
            height: value["height"]
                .as_f64()
                .ok_or("missing WebDriver rect height")?,
        })
    }

    /// WebDriver exposes the computed Float, while WebRender.boxesJSON writes
    /// device coordinates using Float.toString (six fractional digits in the
    /// current Lean runtime). Compare that exact decimal projection, without
    /// an epsilon that could hide a stale layout. The fixture's image is at the
    /// origin, so its render-box union adds no further coordinate arithmetic.
    fn render_projection(self, backing_scale: u32) -> Result<Self> {
        let scale = f64::from(backing_scale);
        let project = |value: f64| -> Result<f64> {
            let device = value * scale;
            if scale == 0.0 || !device.is_finite() {
                return Err("invalid geometry in WebDriver rectangle".into());
            }
            Ok(format!("{device:.6}").parse::<f64>()? / scale)
        };
        Ok(Self {
            x: project(self.x)?,
            y: project(self.y)?,
            width: project(self.width)?,
            height: project(self.height)?,
        })
    }
}

struct ElementDriver {
    secret: String,
    script_session: Value,
    session: String,
    element: String,
}

impl ElementDriver {
    fn start(tab: &mut Tab<'_>) -> Result<Self> {
        let script_session = tab
            .scripting
            .as_ref()
            .ok_or("missing input session")?
            .0
            .clone();
        let started = tab.page.call(
            "",
            &json!({"op":"scriptSession","action":"webdriverStart",
                "session":script_session,"address":"127.0.0.1","port":DRIVER_PORT,
                "platform":"linux","dangerouslyEnable":true}),
            tab.viewport.size,
        )?;
        let mut driver = Self {
            secret: started["secret"]
                .as_str()
                .ok_or("missing WebDriver secret")?
                .to_owned(),
            script_session,
            session: String::new(),
            element: String::new(),
        };
        let session = driver.call(tab, "POST", "session", json!({"capabilities":{}}))?;
        driver.session = session["sessionId"]
            .as_str()
            .ok_or("missing WebDriver session")?
            .to_owned();
        let element = driver.call(
            tab,
            "POST",
            &format!("session/{}/element", driver.session),
            json!({"using":"css selector","value":"#picture"}),
        )?;
        driver.element = element["element-6066-11e4-a52e-4f735466cecf"]
            .as_str()
            .ok_or("missing WebDriver element reference")?
            .to_owned();
        Ok(driver)
    }

    fn call(&self, tab: &mut Tab<'_>, method: &str, path: &str, body: Value) -> Result<Value> {
        let answer = tab.page.call(
            "",
            &json!({"op":"scriptSession","action":"webdriver",
                "session":self.script_session,"method":method,
                "path":format!("/{}/{path}",self.secret),
                "host":format!("127.0.0.1:{DRIVER_PORT}"),"peer":"127.0.0.1",
                "body":if body.is_null(){String::new()}else{body.to_string()}}),
            tab.viewport.size,
        )?;
        assert_eq!(answer["status"], 200, "{method} {path}: {answer}");
        let body: Value =
            serde_json::from_str(answer["body"].as_str().ok_or("missing WebDriver body")?)?;
        Ok(body["value"].clone())
    }

    fn rect(&self, tab: &mut Tab<'_>) -> Result<Rect> {
        Rect::from_driver(&self.call(
            tab,
            "GET",
            &format!("session/{}/element/{}/rect", self.session, self.element),
            Value::Null,
        )?)?
        .render_projection(tab.viewport.backing_scale)
    }
}

/// The render reports device boxes; WebDriver reports CSS pixels. The fixture
/// has one block image, but use the same union as WebDocument.readAnswer op 17.
fn rendered_rect(tab: &mut Tab<'_>, source: u64) -> Result<Rect> {
    let page_size = tab
        .browser
        .as_ref()
        .map_or(Ok(tab.viewport.size), |browser| {
            browser.page_size(&mut tab.page, tab.viewport.size)
        })?;
    let viewport = Viewport {
        size: page_size,
        ..tab.viewport
    };
    let mut request = json!({"op":"render","url":tab.document.url,"checks":false,
        "commands":tab.commands});
    viewport.apply_scale(&mut request);
    let rendered = tab.document.request(&mut tab.page, &request, page_size)?;
    let boxes = rendered["webRender"]["boxes"]
        .as_array()
        .ok_or("missing render boxes")?;
    let mut bounds: Option<[f64; 4]> = None;
    for record in boxes
        .iter()
        .filter(|record| record[0].as_u64() == Some(source))
    {
        let x = record[1].as_f64().ok_or("missing render box x")?;
        let y = record[2].as_f64().ok_or("missing render box y")?;
        let width = record[3].as_f64().ok_or("missing render box width")?;
        let height = record[4].as_f64().ok_or("missing render box height")?;
        bounds = Some(match bounds {
            Some([left, top, right, bottom]) => [
                left.min(x),
                top.min(y),
                right.max(x + width),
                bottom.max(y + height),
            ],
            None => [x, y, x + width, y + height],
        });
    }
    let [left, top, right, bottom] = bounds.ok_or("the image has no render box")?;
    let scale = f64::from(viewport.backing_scale);
    Ok(Rect {
        x: left / scale,
        y: top / scale,
        width: (right - left) / scale,
        height: (bottom - top) / scale,
    })
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn packaged_late_images_refresh_default_input_geometry_and_current_scale() -> Result<()> {
    let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
    let engine = Engine::open(Path::new(&library))?;
    for resize_before_completion in [false, true] {
        let page = engine.session()?;
        let mut other = engine.session()?;
        let document = Document {
            remote: true,
            ..Document::embedded(IMAGE_PAGE, IMAGE_URL)
        };
        let initial_viewport = Viewport::unscaled([480, 240]);
        let mut tab = Tab::new(&engine, page, document, Some(0), false, initial_viewport)?;
        assert!(
            tab.scripting.is_none(),
            "a scriptless initial load stays session-free"
        );
        let inspected = tab.document.request(
            &mut tab.page,
            &json!({"op":"inspect","url":IMAGE_URL}),
            initial_viewport.size,
        )?;
        let source = inspected["nodes"]
            .as_array()
            .ok_or("missing inspected nodes")?
            .iter()
            .find(|node| node["attributes"]["id"] == "picture")
            .and_then(|node| node["id"].as_u64())
            .ok_or("missing image source node")?;
        let mut requests: Vec<Image> = serde_json::from_value(inspected["images"].clone())?;
        assert_eq!(requests.len(), 1);
        // Keep the external resource key used by layout, replacing only the
        // transport URL so the real image transfer is deterministic and local.
        requests[0].url = IMAGE_DATA.into();
        tab.generation = 7;
        tab.document.late_image_plan = Some(ImagePlan {
            owner: network::DocumentOwner::new(&tab.page, tab.generation),
            requests,
            remaining: 4096,
            timeout: Duration::from_secs(5),
        });
        tab.late_images = tab.document.presented_images(&tab.page, tab.generation);
        assert!(
            tab.document
                .presented_images(&tab.page, tab.generation)
                .is_none()
        );
        let event = crate::window::Event {
            kind: 9,
            a: 'Q' as i32,
            ..Default::default()
        };
        let initial = start_default_input_session(
            &mut tab.page,
            &tab.document,
            &event,
            false,
            initial_viewport,
        )?
        .ok_or("the engine declined input-only startup")?;
        crate::check_turn(&initial)?;
        assert_eq!(initial["logs"], json!([]));
        (tab.scripting, tab.commands) = page_scripting(Some(initial), IMAGE_URL, true)?;
        let driver = ElementDriver::start(&mut tab)?;
        let initial = driver.rect(&mut tab)?;
        assert_eq!(initial, rendered_rect(&mut tab, source)?);
        if resize_before_completion {
            tab.resize(
                &engine,
                Viewport {
                    size: [640, 360],
                    backing_scale: 2,
                    text_scale: None,
                },
            )?;
        }
        // Force the session to retain geometry before the image completes.
        let before = driver.rect(&mut tab)?;
        assert_eq!(before, rendered_rect(&mut tab, source)?);
        if resize_before_completion {
            assert_ne!(
                initial.width, before.width,
                "the fixture must exercise a new CSS viewport"
            );
        }
        let mut context = Context::from_waker(std::task::Waker::noop());
        let images = tab
            .late_images
            .as_mut()
            .ok_or("missing presented image plan")?;
        assert_eq!(
            images.advance(&mut other, tab.generation, &mut tab.document, &mut context),
            (false, false)
        );
        assert_eq!(
            images.advance(
                &mut tab.page,
                tab.generation + 1,
                &mut tab.document,
                &mut context
            ),
            (false, false)
        );
        assert_eq!(tab.document.image_count(), 0);
        assert_eq!(
            images.advance(
                &mut tab.page,
                tab.generation,
                &mut tab.document,
                &mut context
            ),
            (false, true)
        );
        assert_eq!(tab.document.image_count(), 1);
        let fresh = rendered_rect(&mut tab, source)?;
        assert_ne!(
            fresh, before,
            "image completion must change the fixture's intrinsic geometry"
        );
        assert_eq!(
            driver.rect(&mut tab)?,
            before,
            "without a current layout receipt the input session still sees the old image state"
        );
        let clock = tab.scripting.as_ref().unwrap().1.presentation.clock;
        let session = tab.scripting.as_ref().unwrap().0.clone();
        tab.refresh_document_layout(&engine)?;
        let after = driver.rect(&mut tab)?;
        assert_eq!(
            after, fresh,
            "the input session and render must use the same current resources and CSS viewport"
        );
        // WebDriver's built-in getter work can advance the engine's instruction
        // clock without a Wake receipt. A zero-elapsed resource turn must observe
        // the engine's returned clock; it must not force that clock back.
        assert!(tab.scripting.as_ref().unwrap().1.presentation.clock >= clock);
        assert_eq!(tab.scripting.as_ref().unwrap().0, session);
        eprintln!(
            "late-image geometry: resized={resize_before_completion} before={before:?} render={fresh:?} refreshed={after:?}"
        );
        assert_eq!(
            other.call("", &json!({"op":"imageInfo"}), initial_viewport.size)?["held"],
            0
        );
    }
    Ok(())
}
