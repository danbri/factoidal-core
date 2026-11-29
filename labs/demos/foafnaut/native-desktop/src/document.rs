use std::borrow::Cow;
use std::error::Error;
use std::fmt::Write as _;
use std::fs::OpenOptions;
use std::io::Read as _;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::time::{Duration, Instant};

use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::engine::{Engine, Session};
use crate::network;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

// Same input bound as the native HTML engine's C-string transport.
const SOURCE_LIMIT: u64 = 16 * 1024 * 1024;

const MAX_RESOURCES: usize = 64;
const MAX_RESOURCE_BYTES: usize = 32 * 1024 * 1024;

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

pub struct Document {
    pub html: Cow<'static, str>,
    pub url: Cow<'static, str>,
    stylesheets: Vec<Value>,
    pub scripts: Vec<Value>,
    pub remote: bool,
    pub base_url: String,
    images: Vec<Value>,
}

impl Document {
    pub fn embedded(html: &'static str, url: &'static str) -> Document {
        Document {
            html: Cow::Borrowed(html),
            url: Cow::Borrowed(url),
            stylesheets: Vec::new(),
            scripts: Vec::new(),
            remote: false,
            base_url: String::new(),
            images: Vec::new(),
        }
    }

    pub fn open(engine: &Engine, path: &Path) -> Result<Document> {
        let path = path.canonicalize()?;
        let mut file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(&path)?;
        let metadata = file.metadata()?;
        if !metadata.is_file() {
            return Err("open a regular HTML file".into());
        }
        if metadata.len() > SOURCE_LIMIT {
            return Err("HTML file exceeds 16 MiB".into());
        }
        let mut bytes = Vec::new();
        (&mut file).take(SOURCE_LIMIT + 1).read_to_end(&mut bytes)?;
        if u64::try_from(bytes.len())? > SOURCE_LIMIT {
            return Err("HTML file exceeds 16 MiB".into());
        }
        let html = engine.decode_document(&bytes, "")?;
        if u64::try_from(html.len())? > SOURCE_LIMIT {
            return Err("decoded HTML exceeds 16 MiB".into());
        }

        // Convert the native absolute path into a file URL before it crosses the
        // ABI. The engine interprets and resolves the URL.
        let mut url = String::from("file://");
        for &byte in path.as_os_str().as_encoded_bytes() {
            if byte.is_ascii_alphanumeric() || b"/-._~".contains(&byte) {
                url.push(char::from(byte));
            } else {
                write!(url, "%{byte:02X}")?;
            }
        }
        Ok(Document {
            html: Cow::Owned(html),
            url: Cow::Owned(url),
            stylesheets: Vec::new(),
            scripts: Vec::new(),
            remote: false,
            base_url: String::new(),
            images: Vec::new(),
        })
    }

    pub async fn navigate(
        engine: &Engine,
        session: &mut Session<'_>,
        url: &str,
        initiator: &str,
        background: bool,
    ) -> Result<Document> {
        let fetched = network::navigation(session, url, initiator, background).await?;
        let html = engine.decode_document(&fetched.bytes, &fetched.content_type)?;
        if u64::try_from(html.len())? > SOURCE_LIMIT {
            return Err("decoded HTML exceeds 16 MiB".into());
        }
        let mut document = Document {
            html: Cow::Owned(html),
            url: Cow::Owned(fetched.url),
            stylesheets: Vec::new(),
            scripts: Vec::new(),
            remote: true,
            base_url: String::new(),
            images: Vec::new(),
        };
        document.load_external(session, background).await?;
        Ok(document)
    }

    async fn load_external(&mut self, session: &mut Session<'_>, background: bool) -> Result<()> {
        let inspection = self.request(session, &json!({"op":"inspect","url":self.url}), [1, 1])?;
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
        for (index, (kind, item)) in resources.enumerate() {
            if index == MAX_RESOURCES || remaining == 0 {
                return Err("document resource limit exceeded".into());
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
            let source = String::from_utf8_lossy(&fetched.bytes);
            remaining = remaining
                .checked_sub(source.len())
                .ok_or("decoded resources exceed 32 MiB")?;
            if source.len() > SOURCE_LIMIT as usize {
                return Err("decoded resource exceeds 16 MiB".into());
            }
            let resource = json!({"nodeId":item.node_id,"url":fetched.url,"source":source});
            if kind == "style" {
                self.stylesheets.push(resource);
            } else {
                self.scripts.push(resource);
            }
        }
        let images: Vec<Image> = serde_json::from_value(inspection["images"].clone())?;
        if !images.is_empty() {
            let info = session.call("", &json!({"op":"imageInfo"}), [1, 1])?;
            if info["held"].as_u64().is_none() {
                return Err("engine does not expose held images".into());
            }
            for image in images.into_iter().take(MAX_RESOURCES) {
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
                let sha256 = format!("{:x}", Sha256::digest(&fetched.bytes));
                session.load_image(&fetched.bytes, &image.key, &sha256)?;
                self.images.push(json!({"key":image.key,"sha256":sha256}));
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

    pub fn layout_options(&self) -> Option<Value> {
        if !self.remote {
            return None;
        }
        Some(
            json!({"url":self.url,"resources":self.stylesheets,"heldImages":self.images,"liberal":true}),
        )
    }

    pub fn request(
        &self,
        page: &mut Session<'_>,
        request: &Value,
        size: [u32; 2],
    ) -> Result<Value> {
        if !self.remote || request["op"] == "scriptSession" {
            return page.call(&self.html, request, size);
        }
        let mut request = request.clone();
        request["liberal"] = json!(true);
        request["resources"] = json!(self.stylesheets);
        if !self.images.is_empty() {
            request["heldImages"] = json!(self.images);
        }
        page.call(&self.html, &request, size)
    }

    pub fn script_count(&self, page: &mut Session<'_>, size: [u32; 2]) -> Result<u64> {
        let reply = self.request(page, &json!({"op":"inspect","url":self.url}), size)?;
        let scripts = reply["scripts"]
            .as_array()
            .ok_or("the engine returned no script descriptors")?;
        let modules = reply["modules"]
            .as_u64()
            .ok_or("the engine returned no module script count")?;
        let handlers = reply["handlers"]
            .as_bool()
            .ok_or("the engine returned no event handler flag")?;
        let classic = scripts
            .iter()
            .filter(|script| script["kind"] != "data")
            .count();
        Ok(u64::try_from(classic)? + modules + u64::from(handlers))
    }
}
