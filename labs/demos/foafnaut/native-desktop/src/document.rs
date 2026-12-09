use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt::Write as _;
use std::fs::OpenOptions;
use std::io::Read as _;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::task::{Context, Poll};
use std::time::{Duration, Instant};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use bubblepop_native_core::document::DocumentInputs;
use bubblepop_native_core::runtime::{
    CachedScriptPlan, DocumentStartup, ScriptPlan, StartupInspection,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::Viewport;
use crate::download::Navigation;
use crate::engine::{Engine, Session};
#[cfg(test)]
use crate::frame_packet;
#[cfg(test)]
use crate::gpu::Scene;
use crate::network;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

// Same input bound as the native HTML engine's C-string transport.
const SOURCE_LIMIT: u64 = 16 * 1024 * 1024;

pub const BLANK_URL: &str = "about:blank";

const MAX_RESOURCES: usize = 64;
const MAX_RESOURCE_BYTES: usize = 32 * 1024 * 1024;
// WebDocument.importedSheets admits at most 4 MiB of decoded imported text.
const MAX_IMPORTED_BYTES: usize = 4 * 1024 * 1024;
const MAX_FONT_BYTES: usize = 8 * 1024 * 1024;
const MAX_PAGE_FONT_BYTES: usize = 16 * 1024 * 1024;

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

#[derive(Deserialize, Serialize)]
struct Image {
    key: String,
    url: String,
}

#[derive(Deserialize)]
struct ImagePhase {
    generation: u64,
    requests: Vec<Image>,
}

struct ImagePlan {
    owner: network::DocumentOwner,
    requests: Vec<Image>,
    remaining: usize,
    timeout: Duration,
}

pub struct LateImages<'engine> {
    owner: network::DocumentOwner,
    requests: std::vec::IntoIter<Image>,
    remaining: usize,
    deadline: Instant,
    active: Option<(String, network::ImageTransfer<'engine>)>,
}

impl<'engine> LateImages<'engine> {
    pub fn in_flight(&self) -> bool {
        self.active.is_some()
    }

    /// Drive only one image at a time. A bounded background worker owns all
    /// late image sockets and never queues ahead of a stylesheet.
    pub fn advance(
        &mut self,
        session: &mut Session<'engine>,
        generation: u64,
        document: &mut Document,
        context: &mut Context<'_>,
    ) -> (bool, bool) {
        if !self.owner.matches(session, generation) {
            return (false, false);
        }
        if self.active.is_none() {
            if self.remaining == 0 || Instant::now() >= self.deadline {
                return (false, false);
            }
            let Some(image) = self.requests.next() else {
                return (false, false);
            };
            let transfer = network::ImageTransfer::start(
                session,
                generation,
                &image.url,
                &document.url,
                self.remaining.min(SOURCE_LIMIT as usize),
                self.deadline,
            );
            if let Ok(transfer) = transfer {
                self.active = Some((image.key, transfer));
            }
        }
        let mut changed = false;
        if let Some((_, transfer)) = &mut self.active {
            let Poll::Ready(result) = transfer.advance(session, generation, context) else {
                return (true, false);
            };
            let (key, _) = self.active.take().expect("active image transfer");
            if let Ok(fetched) = result {
                self.remaining -= fetched.bytes.len();
                changed = document.install_image(session, &key, &fetched.bytes);
            }
        }
        (self.requests.len() != 0, changed)
    }
}

#[derive(Deserialize)]
struct WebFontFace {
    sources: Vec<String>,
}

#[derive(Deserialize)]
struct WebFontPlan {
    faces: Vec<WebFontFace>,
}

#[derive(Clone)]
pub struct Description {
    pub scripts: u64,
    pub has_form: bool,
    pub tab_title: String,
    pub icon_url: Option<String>,
}

/// A native selection. The saved URL identifies this exact path in history.
#[derive(Clone)]
pub struct LocalFile {
    path: PathBuf,
    url: String,
}

impl bubblepop_native_core::navigation::FileGrant for LocalFile {
    fn url(&self) -> &str {
        LocalFile::url(self)
    }
}

impl LocalFile {
    pub fn select(path: &Path) -> Result<Self> {
        let path = path.canonicalize()?;
        // Convert OS path bytes to a file URL before passing it to Lean.
        let mut url = String::from("file://");
        for &byte in path.as_os_str().as_encoded_bytes() {
            if byte.is_ascii_alphanumeric() || b"/-._~".contains(&byte) {
                url.push(char::from(byte));
            } else {
                write!(url, "%{byte:02X}")?;
            }
        }
        Ok(Self { path, url })
    }

    pub fn url(&self) -> &str {
        &self.url
    }

    pub fn read(&self, engine: &Engine, can_save: bool) -> Result<Document> {
        let mut session = engine.session()?;
        let plan = session.call("", &json!({"op":"nativeEpubLimit","url":self.url}), [1, 1])?;
        let epub_limit = plan["limit"].as_u64();
        let bytes = read_selected_file(&self.path, epub_limit.unwrap_or(SOURCE_LIMIT))?;
        if epub_limit.is_some() {
            let reply = session.call(
                &STANDARD.encode(&bytes),
                &json!({"op":"epubReader","allChapters":true}),
                [1, 1],
            )?;
            return Ok(Document::internal(local_source(&reply)?, self.url.clone()));
        }

        let decoded = engine.decode_document(&bytes, "")?;
        if u64::try_from(decoded.source.len())? > SOURCE_LIMIT {
            return Err("decoded HTML exceeds 16 MiB".into());
        }

        let style = session.call(
            &decoded.source,
            &json!({"op":"nativeLocalStylesheet","url":self.url}),
            [1, 1],
        )?;
        let (source, syntax) = match style["name"].as_str() {
            Some(name) => {
                let stylesheet_url = style["url"].as_str().ok_or("missing stylesheet URL")?;
                // A Lean-admitted direct filename is transferred under the selected file's
                // directory. A symbolic link in that directory is refused by the file open.
                let parent = self.path.parent().ok_or("selected file has no directory")?;
                let stylesheet = read_selected_file(&parent.join(name), SOURCE_LIMIT)?;
                let stylesheet = engine.decode_local_stylesheet(&stylesheet)?;
                let reply = session.call(
                    &decoded.source,
                    &json!({"op":"xslt","url":self.url,"stylesheet":stylesheet.source,
                        "stylesheetURL":stylesheet_url}),
                    [1, 1],
                )?;
                let syntax = reply["syntax"]
                    .as_str()
                    .ok_or("missing XSLT output syntax")?;
                (
                    local_source(&reply)?,
                    (!syntax.is_empty()).then(|| syntax.to_owned()),
                )
            }
            None => (decoded.source, None),
        };
        Ok(Document {
            base_url: self.url.clone(),
            encoding: decoded.encoding,
            original_source: distinct_source(can_save, bytes, &source),
            syntax,
            ..Document::internal(source, self.url.clone())
        })
    }
}

fn read_selected_file(path: &Path, limit: u64) -> Result<Vec<u8>> {
    let mut file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW)
        .open(path)?;
    let metadata = file.metadata()?;
    if !metadata.is_file() {
        return Err("open a regular file".into());
    }
    if metadata.len() > limit {
        return Err(format!("selected file exceeds {limit} bytes").into());
    }
    let mut bytes = Vec::new();
    (&mut file).take(limit + 1).read_to_end(&mut bytes)?;
    if u64::try_from(bytes.len())? > limit {
        return Err(format!("selected file exceeds {limit} bytes").into());
    }
    Ok(bytes)
}

fn local_source(reply: &Value) -> Result<String> {
    let source = reply["source"]
        .as_str()
        .ok_or("missing local document source")?;
    if u64::try_from(source.len())? > SOURCE_LIMIT {
        return Err("local document exceeds 16 MiB".into());
    }
    Ok(source.to_owned())
}

// The existing String already owns identical UTF-8 bytes in the common case.
fn distinct_source(can_save: bool, received: Vec<u8>, decoded: &str) -> Option<Vec<u8>> {
    (can_save && received != decoded.as_bytes()).then_some(received)
}

pub struct Document {
    pub html: Cow<'static, str>,
    pub url: Cow<'static, str>,
    encoding: String,
    original_source: Option<Vec<u8>>,
    syntax: Option<String>,
    stylesheets: Vec<Value>,
    stylesheet_failures: Vec<Value>,
    imported_stylesheets: Vec<Value>,
    pub scripts: Vec<Value>,
    pub remote: bool,
    pub base_url: String,
    // Present only on the Lean-generated confirmation, even after its open is consumed.
    outside_confirmation: Option<bool>,
    response_headers: Vec<(String, String)>,
    images: Vec<Value>,
    web_fonts: Vec<Value>,
    description: Option<Description>,
    image_viewport: Option<Viewport>,
    startup_plan: Option<CachedScriptPlan>,
    startup: Option<DocumentStartup>,
    late_image_plan: Option<ImagePlan>,
}

impl Document {
    pub fn script_response_headers(&self, request: &mut Value) {
        // These are raw field values from the final response. Lean parses
        // the combined fields and decides the policies they express.
        for (name, field) in [
            ("content-security-policy", "csp"),
            ("content-security-policy-report-only", "cspReportOnly"),
            ("referrer-policy", "referrerPolicy"),
        ] {
            let values = self
                .response_headers
                .iter()
                .filter(|(key, _)| key == name)
                .map(|(_, value)| value.as_str())
                .collect::<Vec<_>>();
            if !values.is_empty() {
                request[field] = json!(values.join(", "));
            }
        }
    }

    pub fn embedded(html: &'static str, url: &'static str) -> Document {
        Document {
            html: Cow::Borrowed(html),
            url: Cow::Borrowed(url),
            encoding: String::from("UTF-8"),
            original_source: None,
            syntax: None,
            stylesheets: Vec::new(),
            stylesheet_failures: Vec::new(),
            imported_stylesheets: Vec::new(),
            scripts: Vec::new(),
            remote: false,
            base_url: String::new(),
            outside_confirmation: None,
            response_headers: Vec::new(),
            images: Vec::new(),
            web_fonts: Vec::new(),
            description: None,
            image_viewport: None,
            startup_plan: None,
            startup: None,
            late_image_plan: None,
        }
    }

    /// A remote document with its source given, as if fetched from `url` (tests).
    #[cfg(test)]
    pub fn remote_fixture(html: String, url: String) -> Document {
        Document {
            remote: true,
            ..Self::internal(html, url)
        }
    }

    pub fn internal(html: String, url: String) -> Document {
        Document {
            html: Cow::Owned(html),
            url: Cow::Owned(url),
            ..Self::embedded("", "")
        }
    }

    pub fn outside_page(html: String, url: String) -> Self {
        Self {
            outside_confirmation: Some(true),
            ..Self::internal(html, url)
        }
    }

    pub fn outside_confirmation(&self) -> Option<(&str, bool)> {
        self.outside_confirmation
            .map(|ready| (self.url.as_ref(), ready))
    }

    pub fn dispatch_outside(&mut self, url: &str, open: impl FnOnce(&str) -> bool) -> bool {
        if self.outside_confirmation() != Some((url, true)) {
            return false;
        }
        self.outside_confirmation = Some(false);
        open(url)
    }

    pub fn open(engine: &Engine, path: &Path) -> Result<Document> {
        LocalFile::select(path)?.read(engine, false)
    }

    pub fn original_source(&self) -> Option<&[u8]> {
        self.original_source.as_deref()
    }

    pub async fn navigate(
        engine: &Engine,
        session: &mut Session<'_>,
        request: network::NavigationRequest<'_>,
        background: bool,
        allow_download: bool,
        window: Option<(Viewport, u64)>,
        can_save: bool,
    ) -> Result<Navigation<Self>> {
        let fetched =
            match network::navigation(session, request, background, allow_download).await? {
                Navigation::Page(page) => page,
                Navigation::Download(download) => return Ok(Navigation::Download(download)),
            };
        let decoded = engine.decode_document(&fetched.bytes, &fetched.content_type)?;
        if u64::try_from(decoded.source.len())? > SOURCE_LIMIT {
            return Err("decoded HTML exceeds 16 MiB".into());
        }
        let original_source = distinct_source(can_save, fetched.bytes, &decoded.source);
        let mut document = Document {
            html: Cow::Owned(decoded.source),
            url: Cow::Owned(fetched.url),
            encoding: decoded.encoding,
            original_source,
            syntax: None,
            stylesheets: Vec::new(),
            stylesheet_failures: Vec::new(),
            imported_stylesheets: Vec::new(),
            scripts: Vec::new(),
            remote: true,
            base_url: String::new(),
            outside_confirmation: None,
            response_headers: fetched.headers,
            images: Vec::new(),
            web_fonts: Vec::new(),
            description: None,
            image_viewport: window.map(|(viewport, _)| viewport),
            startup_plan: None,
            startup: None,
            late_image_plan: None,
        };
        document
            .load_external(
                session,
                background,
                window.map(|(_, generation)| generation),
            )
            .await?;
        Ok(Navigation::Page(document))
    }

    async fn load_external(
        &mut self,
        session: &mut Session<'_>,
        background: bool,
        window_generation: Option<u64>,
    ) -> Result<()> {
        let inspect = json!({"op":"inspect","url":self.url,"webFontHint":true,"tabTitleHint":true});
        let inspection = self.request(session, &inspect, [1, 1])?;
        self.description = Some(Self::describe_inspection(&inspection)?);
        self.base_url = inspection["baseURL"]
            .as_str()
            .unwrap_or(&self.url)
            .to_owned();
        let styles: Vec<Resource> = serde_json::from_value(inspection["stylesheets"].clone())?;
        let scripts: Vec<Resource> = serde_json::from_value(inspection["scripts"].clone())?;
        let external_scripts = scripts
            .into_iter()
            .filter(|item| item.kind == "classic" && !item.src.is_empty());
        let resources = styles
            .into_iter()
            .map(|item| ("style", item))
            .chain(external_scripts.map(|item| ("script", item)));
        let mut remaining = MAX_RESOURCE_BYTES;
        let deadline = Instant::now() + Duration::from_secs(20);
        for (kind, item) in resources.take(MAX_RESOURCES) {
            let loaded = async {
                if remaining == 0 {
                    return Err::<_, Box<dyn Error>>("document resource limit exceeded".into());
                }
                let fetched = network::subresource(
                    session,
                    kind,
                    &item.url,
                    &self.url,
                    remaining.min(SOURCE_LIMIT as usize),
                    deadline,
                    background,
                )
                .await?;
                let source = self.resource_text(
                    session,
                    &fetched,
                    kind,
                    remaining.min(SOURCE_LIMIT as usize),
                )?;
                remaining -= source.len();
                Ok(json!({"nodeId":item.node_id,"url":fetched.url,"source":source}))
            }
            .await;
            match loaded {
                Ok(resource) if kind == "style" => self.stylesheets.push(resource),
                Ok(resource) => self.scripts.push(resource),
                Err(error) if kind == "style" => self.stylesheet_failures.push(json!({
                    "nodeId":item.node_id,"url":item.url,"reason":error.to_string()
                })),
                // Lean reports an external script that has no supplied source.
                Err(_) => {}
            }
        }
        // Linked sheets can introduce imports, backgrounds and font faces.
        let inspection = if self.stylesheets.is_empty() {
            inspection
        } else {
            self.request(session, &inspect, [1, 1])?
        };
        let inspection = self
            .load_imported_stylesheets(
                session,
                &inspect,
                inspection,
                &mut remaining,
                deadline,
                background,
            )
            .await?;
        let mut images: Vec<Image> = serde_json::from_value(inspection["images"].clone())?;
        if !inspection["backgroundImages"].is_null() {
            let backgrounds: Vec<Image> =
                serde_json::from_value(inspection["backgroundImages"].clone())?;
            let mut requested_images: HashSet<_> =
                images.iter().map(|image| image.key.clone()).collect();
            images.extend(
                backgrounds
                    .into_iter()
                    .filter(|image| requested_images.insert(image.key.clone())),
            );
        }
        let mut late_phase = None;
        if !images.is_empty() {
            let info = session.call("", &json!({"op":"imageInfo"}), [1, 1])?;
            if info["held"].as_u64().is_none() {
                return Err("engine does not expose held images".into());
            }
            images.truncate(MAX_RESOURCES);
            if let Some(generation) = window_generation
                && remaining != 0
                && Instant::now() < deadline
            {
                let details = self.description.as_ref().ok_or("missing page inspection")?;
                let preferences = session.runtime_preferences();
                let mut request =
                    preferences.script_plan_request(details.scripts, details.has_form);
                request["windowImageGeneration"] = json!(generation);
                request["windowImages"] = json!(images);
                let mut startup = session.call("", &request, [1, 1])?;
                if let Some(effect) = startup.get_mut("deferredImages") {
                    let phase: ImagePhase = serde_json::from_value(effect.take())?;
                    if phase.generation != generation {
                        return Err(
                            "engine returned a different image navigation generation".into()
                        );
                    }
                    late_phase = Some((generation, phase.requests));
                    images.clear();
                }
                self.startup_plan = Some(CachedScriptPlan::new(
                    &preferences,
                    ScriptPlan::from_reply(&startup)?,
                ));
            }
            for image in images {
                if remaining == 0 || Instant::now() >= deadline {
                    break;
                }
                let fetched = network::subresource(
                    session,
                    "image",
                    &image.url,
                    &self.url,
                    remaining.min(SOURCE_LIMIT as usize),
                    deadline,
                    background,
                )
                .await;
                let Ok(fetched) = fetched else {
                    // The engine lays out missing images using their fallback.
                    continue;
                };
                remaining -= fetched.bytes.len();
                self.install_image(session, &image.key, &fetched.bytes);
            }
        }
        if inspection["mayHaveWebFonts"] == true {
            self.load_web_fonts(session, deadline, background).await?;
        }
        if let Some((generation, requests)) = late_phase {
            self.late_image_plan = Some(ImagePlan {
                owner: network::DocumentOwner::new(session, generation),
                requests,
                remaining,
                timeout: deadline.saturating_duration_since(Instant::now()),
            });
        }
        Ok(())
    }

    fn install_image(&mut self, session: &mut Session<'_>, key: &str, bytes: &[u8]) -> bool {
        let sha256 = format!("{:x}", Sha256::digest(bytes));
        if session.load_image(bytes, key, &sha256).is_err() {
            return false;
        }
        self.images.push(json!({"key":key,"sha256":sha256}));
        true
    }

    pub fn startup_plan(&self) -> Option<&CachedScriptPlan> {
        self.startup_plan.as_ref()
    }

    pub fn startup(&self) -> Option<&DocumentStartup> {
        self.startup.as_ref()
    }

    pub fn set_startup(&mut self, startup: DocumentStartup) {
        self.startup = Some(startup);
    }

    pub fn script_marker(&self) -> &str {
        self.startup()
            .map_or("", |startup| startup.plan.marker.as_str())
    }

    pub fn startup_diagnostics(&self) -> Value {
        json!({"diagnostics": self.startup().map_or(&[][..], |startup| {
            startup.plan.diagnostics.as_slice()
        })})
    }

    pub fn presented_images<'engine>(
        &mut self,
        session: &Session<'engine>,
        generation: u64,
    ) -> Option<LateImages<'engine>> {
        let ImagePlan {
            owner,
            requests,
            remaining,
            timeout,
        } = self.late_image_plan.take()?;
        if timeout.is_zero() || !owner.matches(session, generation) {
            return None;
        }
        Some(LateImages {
            owner,
            requests: requests.into_iter(),
            remaining,
            deadline: Instant::now() + timeout,
            active: None,
        })
    }

    fn resource_text(
        &self,
        session: &Session<'_>,
        fetched: &network::Fetched,
        kind: &str,
        limit: usize,
    ) -> Result<String> {
        let text =
            session.decode_resource(&fetched.bytes, &fetched.content_type, &self.encoding, kind)?;
        if text.source.len() > limit {
            return Err("decoded document resource limit exceeded".into());
        }
        Ok(text.source)
    }

    async fn load_imported_stylesheets(
        &mut self,
        session: &mut Session<'_>,
        request: &Value,
        mut inspection: Value,
        remaining: &mut usize,
        deadline: Instant,
        background: bool,
    ) -> Result<Value> {
        let mut tried = HashSet::new();
        let mut text_budget = MAX_IMPORTED_BYTES;
        while let Some(imports) = inspection["imports"].as_array() {
            let before = self.imported_stylesheets.len();
            for wanted in imports {
                let budget = text_budget.min(*remaining);
                if budget == 0 || tried.len() == MAX_RESOURCES || Instant::now() >= deadline {
                    break;
                }
                let url = wanted["url"]
                    .as_str()
                    .ok_or("stylesheet import has no URL")?;
                if !tried.insert(url.to_owned()) {
                    continue;
                }
                let fetched = network::subresource(
                    session, "style", url, &self.url, budget, deadline, background,
                )
                .await;
                let Ok(fetched) = fetched else {
                    // Lean still lays out the sheets it received.
                    continue;
                };
                let Ok(source) = self.resource_text(session, &fetched, "style", budget) else {
                    continue;
                };
                *remaining -= source.len();
                text_budget -= source.len();
                let mut sheet = json!({"url":url,"source":source});
                if fetched.url != url {
                    sheet["responseUrl"] = json!(fetched.url);
                }
                self.imported_stylesheets.push(sheet);
            }
            if self.imported_stylesheets.len() == before {
                break;
            }
            inspection = self.request(session, request, [1, 1])?;
        }
        Ok(inspection)
    }

    async fn load_web_fonts(
        &mut self,
        session: &mut Session<'_>,
        deadline: Instant,
        background: bool,
    ) -> Result<()> {
        let request = json!({"op":"fontFaces","url":self.url});
        let Ok(reply) = self.request(session, &request, [1, 1]) else {
            // The page can use its other font families if no plan is available.
            return Ok(());
        };
        let plan: WebFontPlan = serde_json::from_value(reply)?;
        let mut known = HashMap::new();
        let mut remaining = MAX_PAGE_FONT_BYTES;
        for face in &plan.faces {
            for source in &face.sources {
                if remaining == 0 || Instant::now() >= deadline {
                    return Ok(());
                }
                match known.get(source) {
                    Some(true) => break,
                    Some(false) => continue,
                    None => {}
                }
                let fetched = network::subresource(
                    session,
                    "font",
                    source,
                    &self.url,
                    remaining.min(MAX_FONT_BYTES),
                    deadline,
                    background,
                )
                .await;
                let Ok(fetched) = fetched else {
                    known.insert(source, false);
                    continue;
                };
                let sha256 = format!("{:x}", Sha256::digest(&fetched.bytes));
                let loaded = session.load_web_font(&fetched.bytes, &sha256).is_ok();
                known.insert(source, loaded);
                if loaded {
                    remaining -= fetched.bytes.len();
                    self.web_fonts.push(json!({"url":source,"sha256":sha256}));
                    break;
                }
            }
        }
        Ok(())
    }

    pub fn image_count(&self) -> usize {
        self.images.len()
    }

    pub fn stylesheet_count(&self) -> usize {
        self.stylesheets.len()
    }

    /// Borrow the already loaded inputs; file grants, byte decoding and resource
    /// ownership remain in this adapter. Both frame ABIs use the shared fields.
    pub(crate) fn inputs(&self) -> DocumentInputs<'_> {
        DocumentInputs {
            source: &self.html,
            url: &self.url,
            syntax: self.syntax.as_deref(),
            remote: self.remote,
            stylesheets: &self.stylesheets,
            stylesheet_failures: &self.stylesheet_failures,
            imported_stylesheets: &self.imported_stylesheets,
            held_images: &self.images,
            web_fonts: &self.web_fonts,
            image_viewport: self
                .image_viewport
                .map(|viewport| [viewport.size[0], viewport.size[1], viewport.backing_scale]),
            runtime_render: self.startup.as_ref().map(|startup| &startup.plan.render),
        }
    }

    #[cfg(test)]
    pub fn layout_options(&self) -> Option<Value> {
        self.inputs().layout_options()
    }

    pub fn request(
        &self,
        page: &mut Session<'_>,
        request: &Value,
        size: [u32; 2],
    ) -> Result<Value> {
        self.inputs().request(page, request, size)
    }

    /// The same document inputs as a JSON request, with scene arrays carried in
    /// binary sections. Keep the header intact for scroll, links and browser UI.
    #[cfg(test)]
    pub fn frame(
        &self,
        page: &mut Session<'_>,
        request: &Value,
        size: [u32; 2],
    ) -> Result<(Value, Scene)> {
        self.with_frame(page, request, size, |packet| {
            let (header, sections) = frame_packet::decode_packet(packet)?;
            let scene = frame_packet::scene_from_frame(&header, &sections)?;
            Ok((header, scene))
        })
    }

    /// Browser header and either checked GPU wire, without copying layout
    /// arrays. Consumers of those sections use `with_frame` while bytes live.
    pub fn render_frame(
        &self,
        page: &mut Session<'_>,
        request: &Value,
        size: [u32; 2],
    ) -> Result<bubblepop_native_renderer::frame::Frame> {
        self.with_frame(
            page,
            request,
            size,
            bubblepop_native_renderer::frame::Frame::decode,
        )
    }

    /// Inspect a borrowed packet before the engine answer is released. Both
    /// scene decoding and packet inspection use the same document preparation.
    pub fn with_frame<T>(
        &self,
        page: &mut Session<'_>,
        request: &Value,
        size: [u32; 2],
        consume: impl FnOnce(&[u8]) -> Result<T>,
    ) -> Result<T> {
        page.with_frame(&self.html, &self.prepared_request(request), size, consume)
    }

    /// JSON and binary requests delegate to the same portable preparation.
    fn prepared_request<'a>(&self, request: &'a Value) -> Cow<'a, Value> {
        self.inputs().prepared_request(request)
    }

    pub fn describe(&self, page: &mut Session<'_>, size: [u32; 2]) -> Result<Description> {
        if let Some(description) = &self.description {
            return Ok(description.clone());
        }
        let reply = self.request(
            page,
            &json!({"op":"inspect","url":self.url,"tabTitleHint":true}),
            size,
        )?;
        Self::describe_inspection(&reply)
    }

    fn describe_inspection(reply: &Value) -> Result<Description> {
        let tab_title = reply["tabTitle"]
            .as_str()
            .ok_or("the engine returned no tab title")?;
        let StartupInspection { scripts, has_form } = StartupInspection::from_reply(reply)?;
        Ok(Description {
            scripts,
            has_form,
            tab_title: tab_title.to_owned(),
            icon_url: reply["icon"].as_str().map(str::to_owned),
        })
    }
}

#[cfg(test)]
mod css_runtime_tests;

#[cfg(test)]
mod late_image_session_tests;

#[cfg(test)]
mod runtime_settings_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn description_requires_the_engine_startup_script_count() -> Result<()> {
        let mut inspection = json!({
            "tabTitle": "Script page",
            "scripts": [{"kind": "classic"}, {"kind": "data"}],
            "modules": 1,
            "handlers": true,
        });
        let Err(error) = Document::describe_inspection(&inspection) else {
            panic!("inspection accepted without startupScripts");
        };
        assert_eq!(
            error.to_string(),
            "the engine returned no startup script count"
        );

        inspection["startupScripts"] = json!(7);
        assert_eq!(Document::describe_inspection(&inspection)?.scripts, 7);
        Ok(())
    }

    /// Reused by real resource and refused-runtime fixtures. Keep GPU words
    /// exact, including signed zero; no tolerance can hide a transport drift.
    pub(super) fn assert_binary_scene(reference: &Value, scene: &Scene) -> Result<()> {
        let expected: Scene = serde_json::from_value(reference.clone())?;
        assert_eq!(scene.abi, expected.abi);
        assert_eq!(
            [scene.width, scene.height],
            [expected.width, expected.height]
        );
        assert_eq!(scene.wgsl, expected.wgsl);
        assert_eq!(scene.data.len(), expected.data.len());
        for (index, (actual, expected)) in scene.data.iter().zip(&expected.data).enumerate() {
            assert_eq!(actual.to_bits(), expected.to_bits(), "scene word {index}");
        }
        assert_eq!(scene.tiles, expected.tiles);
        Ok(())
    }

    #[test]
    fn frame_transport_keeps_document_resources_and_local_syntax() {
        let mut document = Document::embedded("<p>Resources</p>", "https://example.test/");
        document.remote = true;
        document.stylesheets =
            vec![json!({"url":"https://example.test/style.css","source":"p{color:blue}"})];
        document.stylesheet_failures =
            vec![json!({"url":"https://example.test/missing.css","error":"refused"})];
        document.images = vec![json!({"url":"https://example.test/image.png","key":"image-1"})];
        document.imported_stylesheets =
            vec![json!({"url":"https://example.test/import.css","source":"p{margin:0}"})];
        document.web_fonts =
            vec![json!({"url":"https://example.test/font.ttf","sha256":"font-digest"})];
        document.image_viewport = Some(Viewport {
            size: [800, 600],
            backing_scale: 2,
            text_scale: None,
        });
        let original = json!({"op":"render","url":document.url,"nativeLinkFrame":7,
            "nativeScroll":true,"shell":{"scroll":120},"commands":[],"checks":false});
        let prepared = document.prepared_request(&original);
        assert_eq!(prepared["resources"], json!(document.stylesheets));
        assert_eq!(
            prepared["resourceFailures"],
            json!(document.stylesheet_failures)
        );
        assert_eq!(prepared["heldImages"], json!(document.images));
        assert_eq!(prepared["imported"], json!(document.imported_stylesheets));
        assert_eq!(prepared["webFonts"], json!(document.web_fonts));
        assert_eq!(prepared["imageViewport"], json!([800, 600, 2]));
        for key in [
            "op",
            "url",
            "nativeLinkFrame",
            "nativeScroll",
            "shell",
            "commands",
            "checks",
        ] {
            assert_eq!(prepared[key], original[key]);
        }
        // Script sessions receive resources through their layout object, not a
        // second set added to the turn by a transport choice.
        let script = json!({"op":"scriptSession","layout":document.layout_options()});
        assert!(matches!(
            document.prepared_request(&script),
            Cow::Borrowed(_)
        ));
        document.remote = false;
        document.syntax = Some("xml".to_owned());
        assert_eq!(document.prepared_request(&original)["syntax"], "xml");
        assert!(original.get("syntax").is_none());
    }

    #[test]
    fn external_confirmation_moves_exact_bytes_once_to_the_os_effect() {
        const MAIL: &str = "mailto:author@example.org?subject=one%20two";
        let mut untrusted = Document::internal("<p>Look alike</p>".to_owned(), MAIL.to_owned());
        assert!(!untrusted.dispatch_outside(MAIL, |_| panic!("untrusted document opened a URL")));
        let mut confirmed =
            Document::outside_page("<p>Confirmation</p>".to_owned(), MAIL.to_owned());
        assert!(!confirmed.dispatch_outside("tel:+441234", |_| panic!("wrong URL was opened")));
        let mut bytes = Vec::new();
        assert!(confirmed.dispatch_outside(MAIL, |url| {
            bytes.extend_from_slice(url.as_bytes());
            true
        }));
        assert_eq!(bytes, MAIL.as_bytes());
        assert_eq!(confirmed.outside_confirmation(), Some((MAIL, false)));
        assert!(!confirmed.dispatch_outside(MAIL, |_| panic!("confirmation was replayed")));
    }

    #[test]
    fn only_different_sources_are_retained_in_save_capable_documents() {
        let utf8 = "a".repeat(1024 * 1024);
        let identical = distinct_source(true, utf8.as_bytes().to_vec(), &utf8);
        let held = identical.as_ref().map_or(0, Vec::capacity);
        assert_eq!(held, 0);
        println!(
            "1 MiB UTF-8 source held {held} duplicate heap bytes, {} inline bytes",
            std::mem::size_of_val(&identical)
        );
        let legacy = b"<p>Caf\xe9</p>";
        assert_eq!(distinct_source(false, legacy.to_vec(), "<p>Café</p>"), None);
        let exact = distinct_source(true, legacy.to_vec(), "<p>Café</p>");
        assert_eq!(exact.as_deref(), Some(legacy.as_slice()));
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_decodes_resource_bytes_and_reports_missing_scripts() -> Result<()> {
        const HTML: &str = concat!(
            r#"<script src="data:text/javascript;base64,*"></script>"#,
            r#"<script src="data:text/javascript;charset=windows-1252;base64,Y29uc29sZS5sb2coJ2NhZuknKQ=="></script>"#,
            r#"<script>console.log("inline still ran")</script>"#,
        );
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut session = engine.session()?;
        let decoded = session.decode_resource(
            &[0xEF, 0xBB, 0xBF, b'a', 0],
            "text/css; charset=windows-1252",
            "",
            "style",
        )?;
        assert_eq!(decoded.encoding, "UTF-8");
        assert_eq!(decoded.source, "a\0");

        let mut document = Document {
            remote: true,
            ..Document::embedded(HTML, "https://example.test/")
        };
        pollster::block_on(document.load_external(&mut session, false, None))?;
        assert_eq!(document.scripts.len(), 1);
        let viewport = Viewport::unscaled([480, 240]);
        let turn = crate::start_document(&mut session, &mut document, 3, false, viewport)?
            .ok_or("document did not start its script session")?;
        assert_eq!(turn["logs"], json!(["café", "inline still ran"]));
        assert_eq!(turn["errors"].as_array().map(Vec::len), Some(1));
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_applies_nested_stylesheet_imports() -> Result<()> {
        const OUTER: &str = "data:text/css;base64,QGltcG9ydCB1cmwoImRhdGE6dGV4dC9jc3M7YmFzZTY0LGNIdG1iMjUwTFhOcGVtVTZNelp3ZUR0aVlXTnJaM0p2ZFc1a0xXTnZiRzl5T2lNMk5qTXpPVGw5Iik7";
        const NESTED: &str =
            "data:text/css;base64,cHtmb250LXNpemU6MzZweDtiYWNrZ3JvdW5kLWNvbG9yOiM2NjMzOTl9";
        const HTML: &str = concat!(
            r#"<style>@import url("data:text/css;base64,*"); @import url("data:text/css;base64,QGltcG9ydCB1cmwoImRhdGE6dGV4dC9jc3M7YmFzZTY0LGNIdG1iMjUwTFhOcGVtVTZNelp3ZUR0aVlXTnJaM0p2ZFc1a0xXTnZiRzl5T2lNMk5qTXpPVGw5Iik7");</style>"#,
            "<p>Nested style</p>",
        );
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut session = engine.session()?;
        let mut document = Document {
            remote: true,
            ..Document::embedded(HTML, "https://example.test/")
        };
        let render = json!({"op":"render","url":document.url,"checks":false});
        let size = [480, 240];
        let before = document.request(&mut session, &render, size)?;
        pollster::block_on(document.load_external(&mut session, false, None))?;
        assert_eq!(document.imported_stylesheets.len(), 2);
        assert_eq!(document.imported_stylesheets[0]["url"], OUTER);
        assert_eq!(document.imported_stylesheets[1]["url"], NESTED);
        assert_eq!(
            document.layout_options().unwrap()["imported"],
            json!(document.imported_stylesheets)
        );
        let after = document.request(&mut session, &render, size)?;
        assert_ne!(before["data"], after["data"]);
        // An independent session receives the same final resource view through
        // the binary ABI. No resource or syntax branch is reimplemented there.
        let mut binary_page = engine.session()?;
        let (header, scene) = document.frame(&mut binary_page, &render, size)?;
        assert_binary_scene(&after, &scene)?;
        for field in ["boxes", "glyphRuns", "links"] {
            assert_eq!(
                header["webRender"][field], after["webRender"][field],
                "{field}"
            );
        }
        Ok(())
    }

    const IMAGE_HTML: &str = concat!(
        "<style>img{width:32px;height:32px} p{background:#c0d0e0}</style>",
        "<p>Image fixture</p><img alt='blue swatch' src='http://127.0.0.1:1/swatch.png'>",
    );

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_late_images_replace_the_fallback_on_the_owning_document() -> Result<()> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut session = engine.session()?;
        let mut other = engine.session()?;
        let mut document = Document {
            remote: true,
            ..Document::embedded(IMAGE_HTML, "https://example.test/")
        };
        let size = [480, 240];
        let render = json!({"op":"render","url":document.url,"checks":false});
        let inspection = document.request(
            &mut session,
            &json!({"op":"inspect","url":document.url}),
            size,
        )?;
        let mut requests: Vec<Image> = serde_json::from_value(inspection["images"].clone())?;
        assert_eq!(requests.len(), 1);
        // Preserve the inspected external image key and supply deterministic
        // bytes without opening a socket in this scene-only check.
        requests[0].url = "data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAIAAACQd1PeAAAADElEQVR4nGNQCFgAAAGkARElzLOcAAAAAElFTkSuQmCC".to_owned();
        let generation = 7;
        document.late_image_plan = Some(ImagePlan {
            owner: network::DocumentOwner::new(&session, generation),
            requests,
            remaining: 4096,
            timeout: Duration::from_secs(5),
        });
        let before = document.request(&mut session, &render, size)?;
        assert_eq!(document.image_count(), 0);
        let mut images = document
            .presented_images(&session, generation)
            .ok_or("no presented images")?;
        assert!(document.presented_images(&session, generation).is_none());

        let mut context = Context::from_waker(std::task::Waker::noop());
        assert_eq!(
            images.advance(&mut other, generation, &mut document, &mut context),
            (false, false)
        );
        assert_eq!(
            images.advance(&mut session, generation + 1, &mut document, &mut context),
            (false, false)
        );
        assert_eq!(document.image_count(), 0);
        assert_eq!(
            document.request(&mut session, &render, size)?["data"],
            before["data"]
        );

        assert_eq!(
            images.advance(&mut session, generation, &mut document, &mut context),
            (false, true)
        );
        assert_eq!(document.image_count(), 1);
        let after = document.request(&mut session, &render, size)?;
        assert_ne!(before["data"], after["data"]);
        assert_eq!(
            session.call("", &json!({"op":"imageInfo"}), size)?["held"],
            1
        );
        assert_eq!(other.call("", &json!({"op":"imageInfo"}), size)?["held"], 0);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the exact renderer with deferredImages"]
    fn packaged_lean_initial_image_plan_keeps_script_form_and_headless_eager() -> Result<()> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut session = engine.session()?;
        let mut document = Document {
            remote: true,
            ..Document::embedded(IMAGE_HTML, "https://example.test/")
        };
        pollster::block_on(document.load_external(&mut session, false, Some(4)))?;
        assert_eq!(document.image_count(), 0);
        assert!(document.presented_images(&session, 4).is_some());

        for (prefix, generation) in [
            ("<script>let x = 1</script>", Some(5)),
            ("<form><input name='x'></form>", Some(6)),
            ("", None),
        ] {
            let mut session = engine.session()?;
            let mut document = Document {
                remote: true,
                ..Document::internal(
                    format!("{prefix}{IMAGE_HTML}"),
                    "https://example.test/".to_owned(),
                )
            };
            pollster::block_on(document.load_external(&mut session, false, generation))?;
            // Lean refuses the fixture's private address in the eager lane.
            assert_eq!(document.image_count(), 0);
            assert_eq!(
                document
                    .startup_plan()
                    .and_then(|cached| cached.for_preferences(&session.runtime_preferences()))
                    .map(|plan| plan.run),
                generation.map(|_| true)
            );
            assert!(document.late_image_plan.is_none());
        }

        let mut document = Document {
            remote: true,
            ..Document::embedded("<p>No images</p>", "https://example.test/")
        };
        pollster::block_on(document.load_external(&mut session, false, Some(7)))?;
        assert!(document.startup_plan.is_none());
        assert!(document.late_image_plan.is_none());
        Ok(())
    }

    #[test]
    fn script_layout_keeps_the_initial_image_viewport_on_resize() {
        let mut document = Document {
            remote: true,
            ..Document::embedded("", "https://example.test/")
        };
        assert!(
            document
                .layout_options()
                .unwrap()
                .get("imageViewport")
                .is_none()
        );

        document.image_viewport = Some(Viewport {
            size: [2560, 1600],
            backing_scale: 2,
            text_scale: None,
        });
        let mut resized = json!({});
        Viewport::unscaled([900, 600]).apply_script_layout(&document, &mut resized);
        assert_eq!(resized["layout"]["imageViewport"], json!([2560, 1600, 2]));
        assert!(resized["layout"].get("zoomUnit").is_none());
    }
}
