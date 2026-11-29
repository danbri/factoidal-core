use std::borrow::Cow;
use std::error::Error;
use std::fmt::Write as _;
use std::fs::OpenOptions;
use std::io::Read as _;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

use serde_json::{Value, json};

use crate::engine::{Engine, Session};
use crate::network;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

// Same input bound as the native HTML engine's C-string transport.
const SOURCE_LIMIT: u64 = 16 * 1024 * 1024;

pub struct Document {
    pub html: Cow<'static, str>,
    pub url: Cow<'static, str>,
}

impl Document {
    pub fn embedded(html: &'static str, url: &'static str) -> Document {
        Document {
            html: Cow::Borrowed(html),
            url: Cow::Borrowed(url),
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
        })
    }

    pub fn navigate(engine: &Engine, url: &str) -> Result<Document> {
        let mut session = engine.session()?;
        let fetched = network::navigation(&mut session, url, "")?;
        let html = engine.decode_document(&fetched.bytes, &fetched.content_type)?;
        if u64::try_from(html.len())? > SOURCE_LIMIT {
            return Err("decoded HTML exceeds 16 MiB".into());
        }
        Ok(Document {
            html: Cow::Owned(html),
            url: Cow::Owned(fetched.url),
        })
    }

    pub fn request(
        &self,
        page: &mut Session<'_>,
        request: &Value,
        size: [u32; 2],
    ) -> Result<Value> {
        page.call(&self.html, request, size)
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
