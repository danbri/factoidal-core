//! The subresources of a document loaded from the network (issue
//! https://github.com/danbri/factoidal-core/issues/1473): stylesheets, `@import` sheets, classic
//! scripts, images and web fonts. The order of the desktop host (`native-desktop`
//! `Document::load_external`): the engine says what the document needs (`inspect`, then
//! `fontFaces`), the host fetches each item through the engine's transfer controller and gives the
//! bytes back (decoded text in the frame request, image and font bytes installed in the session).
//! The fields of the frame and start requests are those of the desktop (`DocumentInputs`).
//!
//! Not here yet: the desktop's late image phase (`windowImages`, images after the first frame),
//! `imageViewport`, script network turns (`network`) and the response headers of the document.

use std::collections::{HashMap, HashSet};
use std::time::{Duration, Instant};

use bubblepop_native_core::document::DocumentInputs;
use bubblepop_native_core::loading::Fetched;
use bubblepop_native_core::query::EngineQuery;
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::Result;

/// The desktop's limits (`native-desktop/src/document.rs`).
const SOURCE_LIMIT: usize = 16 * 1024 * 1024;
const MAX_RESOURCES: usize = 64;
const MAX_RESOURCE_BYTES: usize = 32 * 1024 * 1024;
const MAX_IMPORTED_BYTES: usize = 4 * 1024 * 1024;
const MAX_FONT_BYTES: usize = 8 * 1024 * 1024;
const MAX_PAGE_FONT_BYTES: usize = 16 * 1024 * 1024;
const RESOURCE_TIMEOUT: Duration = Duration::from_secs(20);

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Resource {
    node_id: u64,
    url: String,
    #[serde(default)]
    kind: String,
    #[serde(default)]
    src: String,
}

#[derive(Deserialize)]
struct Image {
    key: String,
    url: String,
}

#[derive(Deserialize)]
struct WebFontFace {
    sources: Vec<String>,
}

#[derive(Deserialize)]
struct WebFontPlan {
    faces: Vec<WebFontFace>,
}

/// The loaded subresources of one network document, in the wire form of the desktop.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Resources {
    pub stylesheets: Vec<Value>,
    pub stylesheet_failures: Vec<Value>,
    pub imported: Vec<Value>,
    pub scripts: Vec<Value>,
    pub images: Vec<Value>,
    pub web_fonts: Vec<Value>,
    /// The fields of the document's final response (`loading::Fetched::headers`).
    pub response_headers: Vec<(String, String)>,
}

impl Resources {
    /// The document inputs of a network document (`remote`: `liberal`, `resources`, ...).
    pub fn inputs<'a>(&'a self, source: &'a str, url: &'a str) -> DocumentInputs<'a> {
        DocumentInputs {
            source,
            url,
            remote: true,
            stylesheets: &self.stylesheets,
            stylesheet_failures: &self.stylesheet_failures,
            imported_stylesheets: &self.imported,
            held_images: &self.images,
            web_fonts: &self.web_fonts,
            ..DocumentInputs::default()
        }
    }

    /// The raw policy fields of the document response in the script session start, as the
    /// desktop's `Document::script_response_headers`; Lean parses them and decides the policies.
    pub fn script_response_headers(&self, request: &mut Value) {
        for (name, field) in [
            ("content-security-policy", "csp"),
            ("content-security-policy-report-only", "cspReportOnly"),
            ("referrer-policy", "referrerPolicy"),
        ] {
            let values: Vec<&str> = self
                .response_headers
                .iter()
                .filter(|(key, _)| key.eq_ignore_ascii_case(name))
                .map(|(_, value)| value.as_str())
                .collect();
            if !values.is_empty() {
                request[field] = serde_json::json!(values.join(", "));
            }
        }
    }
}

/// The host transfers: each moves bytes or installs them in the session. The engine decides
/// the request (`subresource` transfer), the decoding and what an image or font is.
pub(crate) trait Transport<Q> {
    fn fetch(
        &mut self,
        page: &mut Q,
        kind: &str,
        url: &str,
        document_url: &str,
        limit: usize,
        deadline: Instant,
    ) -> Result<Fetched>;
    /// `web_resource_decode_call_bin`: the text of a style or script resource.
    fn decode(&mut self, bytes: &[u8], content_type: &str, encoding: &str, kind: &str)
    -> Result<String>;
    fn image(&mut self, page: &mut Q, bytes: &[u8], key: &str, sha256: &str) -> Result<()>;
    fn font(&mut self, page: &mut Q, bytes: &[u8], sha256: &str) -> Result<()>;
}

/// Loads what the document (`source` at `url`, decoded from `encoding`) needs, with the
/// desktop's limits: 64 items of each list, 32 MiB of resources, 16 MiB of fonts, 20 s.
pub(crate) fn load<Q: EngineQuery, T: Transport<Q>>(
    page: &mut Q,
    transport: &mut T,
    source: &str,
    url: &str,
    encoding: &str,
) -> Result<Resources> {
    let mut loaded = Resources::default();
    let inspect = json!({"op":"inspect","url":url,"webFontHint":true,"tabTitleHint":true});
    let mut inspection = loaded.inputs(source, url).request(page, &inspect, [1, 1])?;
    let styles: Vec<Resource> = serde_json::from_value(inspection["stylesheets"].clone())?;
    let scripts: Vec<Resource> =
        serde_json::from_value(inspection["scripts"].clone()).unwrap_or_default();
    let external_scripts = scripts
        .into_iter()
        .filter(|item| item.kind == "classic" && !item.src.is_empty());
    let resources = styles
        .into_iter()
        .map(|item| ("style", item))
        .chain(external_scripts.map(|item| ("script", item)));
    let mut remaining = MAX_RESOURCE_BYTES;
    let deadline = Instant::now() + RESOURCE_TIMEOUT;
    for (kind, item) in resources.take(MAX_RESOURCES) {
        let limit = remaining.min(SOURCE_LIMIT);
        let result = (|| -> Result<Value> {
            if remaining == 0 {
                return Err("document resource limit exceeded".into());
            }
            let fetched = transport.fetch(page, kind, &item.url, url, limit, deadline)?;
            let text = transport.decode(&fetched.bytes, &fetched.content_type, encoding, kind)?;
            if text.len() > limit {
                return Err("decoded document resource limit exceeded".into());
            }
            remaining -= text.len();
            Ok(json!({"nodeId":item.node_id,"url":fetched.url,"source":text}))
        })();
        match result {
            Ok(resource) if kind == "style" => loaded.stylesheets.push(resource),
            Ok(resource) => loaded.scripts.push(resource),
            Err(error) if kind == "style" => loaded.stylesheet_failures.push(json!({
                "nodeId":item.node_id,"url":item.url,"reason":error.to_string()
            })),
            // Lean reports an external script that has no supplied source.
            Err(_) => {}
        }
    }
    if !loaded.stylesheets.is_empty() {
        inspection = loaded.inputs(source, url).request(page, &inspect, [1, 1])?;
    }
    // Imported sheets, in rounds while the engine names new ones.
    let mut tried = HashSet::new();
    let mut text_budget = MAX_IMPORTED_BYTES;
    while let Some(imports) = inspection["imports"].as_array().cloned() {
        let before = loaded.imported.len();
        for wanted in &imports {
            let budget = text_budget.min(remaining);
            if budget == 0 || tried.len() == MAX_RESOURCES || Instant::now() >= deadline {
                break;
            }
            let wanted_url = wanted["url"].as_str().ok_or("stylesheet import has no URL")?;
            if !tried.insert(wanted_url.to_owned()) {
                continue;
            }
            let Ok(fetched) = transport.fetch(page, "style", wanted_url, url, budget, deadline)
            else {
                continue;
            };
            let Ok(text) = transport.decode(&fetched.bytes, &fetched.content_type, encoding, "style")
            else {
                continue;
            };
            if text.len() > budget {
                continue;
            }
            remaining -= text.len();
            text_budget -= text.len();
            let mut sheet = json!({"url":wanted_url,"source":text});
            if fetched.url != wanted_url {
                sheet["responseUrl"] = json!(fetched.url);
            }
            loaded.imported.push(sheet);
        }
        if loaded.imported.len() == before {
            break;
        }
        inspection = loaded.inputs(source, url).request(page, &inspect, [1, 1])?;
    }
    // Images and CSS background images, once each.
    let mut images: Vec<Image> =
        serde_json::from_value(inspection["images"].clone()).unwrap_or_default();
    if let Ok(backgrounds) =
        serde_json::from_value::<Vec<Image>>(inspection["backgroundImages"].clone())
    {
        let mut keys: HashSet<_> = images.iter().map(|image| image.key.clone()).collect();
        images.extend(backgrounds.into_iter().filter(|image| keys.insert(image.key.clone())));
    }
    for image in images.into_iter().take(MAX_RESOURCES) {
        if remaining == 0 || Instant::now() >= deadline {
            break;
        }
        let limit = remaining.min(SOURCE_LIMIT);
        let Ok(fetched) = transport.fetch(page, "image", &image.url, url, limit, deadline) else {
            // The engine lays out a missing image with its fallback.
            continue;
        };
        let sha256 = format!("{:x}", Sha256::digest(&fetched.bytes));
        if transport.image(page, &fetched.bytes, &image.key, &sha256).is_ok() {
            remaining = remaining.saturating_sub(fetched.bytes.len());
            loaded.images.push(json!({"key":image.key,"sha256":sha256}));
        }
    }
    if inspection["mayHaveWebFonts"] == true {
        load_web_fonts(page, transport, &mut loaded, source, url, deadline)?;
    }
    Ok(loaded)
}

fn load_web_fonts<Q: EngineQuery, T: Transport<Q>>(
    page: &mut Q,
    transport: &mut T,
    loaded: &mut Resources,
    source: &str,
    url: &str,
    deadline: Instant,
) -> Result<()> {
    let request = json!({"op":"fontFaces","url":url});
    let Ok(reply) = loaded.inputs(source, url).request(page, &request, [1, 1]) else {
        // The page can use its other font families if no plan is available.
        return Ok(());
    };
    let plan: WebFontPlan = serde_json::from_value(reply)?;
    let mut known: HashMap<String, bool> = HashMap::new();
    let mut remaining = MAX_PAGE_FONT_BYTES;
    for face in &plan.faces {
        for font in &face.sources {
            if remaining == 0 || Instant::now() >= deadline {
                return Ok(());
            }
            match known.get(font) {
                Some(true) => break,
                Some(false) => continue,
                None => {}
            }
            let limit = remaining.min(MAX_FONT_BYTES);
            let Ok(fetched) = transport.fetch(page, "font", font, url, limit, deadline) else {
                known.insert(font.clone(), false);
                continue;
            };
            let sha256 = format!("{:x}", Sha256::digest(&fetched.bytes));
            let ok = transport.font(page, &fetched.bytes, &sha256).is_ok();
            known.insert(font.clone(), ok);
            if ok {
                remaining = remaining.saturating_sub(fetched.bytes.len());
                loaded.web_fonts.push(json!({"url":font,"sha256":sha256}));
                break;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An engine that names one stylesheet, one image and one web font, and a transport that
    /// records each transfer.
    struct Page {
        inspections: Vec<Value>,
    }

    impl EngineQuery for Page {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            match request["op"].as_str() {
                Some("inspect") => {
                    self.inspections.push(request.clone());
                    Ok(json!({
                        "stylesheets":[{"nodeId":3,"url":"https://example.org/a.css"},
                            {"nodeId":4,"url":"https://example.org/missing.css"}],
                        "scripts":[{"kind":"classic","src":"s.js","nodeId":5,
                            "url":"https://example.org/s.js"}],
                        "images":[{"key":"img-1","url":"https://example.org/i.png"}],
                        "backgroundImages":[{"key":"img-1","url":"https://example.org/i.png"}],
                        "mayHaveWebFonts":true,
                    }))
                }
                Some("fontFaces") => Ok(json!({"faces":[{"sources":[
                    "https://example.org/f.woff2"]}]})),
                _ => Ok(json!({})),
            }
        }
    }

    #[derive(Default)]
    struct Recorder {
        fetched: Vec<(String, String)>,
        images: Vec<String>,
        fonts: usize,
    }

    impl Transport<Page> for Recorder {
        fn fetch(
            &mut self,
            _: &mut Page,
            kind: &str,
            url: &str,
            document_url: &str,
            _: usize,
            _: Instant,
        ) -> Result<Fetched> {
            assert_eq!(document_url, "https://example.org/");
            self.fetched.push((kind.to_owned(), url.to_owned()));
            if url.contains("missing") {
                return Err("HTTP 404".into());
            }
            Ok(Fetched {
                url: url.to_owned(),
                content_type: String::new(),
                headers: Vec::new(),
                bytes: format!("bytes of {url}").into_bytes(),
            })
        }

        fn decode(&mut self, bytes: &[u8], _: &str, encoding: &str, _: &str) -> Result<String> {
            assert_eq!(encoding, "UTF-8");
            Ok(String::from_utf8(bytes.to_vec())?)
        }

        fn image(&mut self, _: &mut Page, _: &[u8], key: &str, _: &str) -> Result<()> {
            self.images.push(key.to_owned());
            Ok(())
        }

        fn font(&mut self, _: &mut Page, _: &[u8], _: &str) -> Result<()> {
            self.fonts += 1;
            Ok(())
        }
    }

    #[test]
    fn stylesheet_script_image_and_font_are_fetched_and_go_in_the_requests() -> Result<()> {
        let mut page = Page { inspections: Vec::new() };
        let mut transport = Recorder::default();
        let url = "https://example.org/";
        let loaded = load(&mut page, &mut transport, "<p>", url, "UTF-8")?;
        assert_eq!(
            transport.fetched,
            vec![
                ("style".into(), "https://example.org/a.css".into()),
                ("style".into(), "https://example.org/missing.css".into()),
                ("script".into(), "https://example.org/s.js".into()),
                ("image".into(), "https://example.org/i.png".into()),
                ("font".into(), "https://example.org/f.woff2".into()),
            ]
        );
        assert_eq!(transport.images, ["img-1"]);
        assert_eq!(transport.fonts, 1);
        assert_eq!(loaded.stylesheets[0]["source"], "bytes of https://example.org/a.css");
        assert_eq!(loaded.stylesheet_failures[0]["nodeId"], 4);
        assert_eq!(loaded.scripts[0]["nodeId"], 5);
        // The second inspection carries the loaded sheet, as on the desktop.
        assert_eq!(page.inspections.len(), 2);
        assert_eq!(page.inspections[1]["resources"], json!(loaded.stylesheets));
        // A frame request gets the desktop's fields.
        let frame = loaded
            .inputs("<p>", url)
            .prepare_owned_request(json!({"op":"render"}));
        assert_eq!(frame["liberal"], true);
        assert_eq!(frame["resources"], json!(loaded.stylesheets));
        assert_eq!(frame["resourceFailures"], json!(loaded.stylesheet_failures));
        assert_eq!(frame["heldImages"], json!(loaded.images));
        assert_eq!(frame["webFonts"], json!(loaded.web_fonts));
        // The UIKit document runtime adds the same fields to its frame requests.
        let runtime = crate::document_runtime::DocumentRuntime::with_resources(loaded.clone());
        let links = crate::document_runtime::PresentedLinks::default();
        let frame = runtime.frame_request(json!({"op":"render"}), &links)?;
        assert_eq!(frame["resources"], json!(loaded.stylesheets));
        assert_eq!(frame["heldImages"], json!(loaded.images));
        assert_eq!(frame["liberal"], true);
        Ok(())
    }
}
