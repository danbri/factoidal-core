//! The bytes of the offline page, `foafnaut://offline` (issue
//! https://github.com/danbri/factoidal-core/issues/1473). Owner, 2026-12-07, verbatim: "Save this
//! rex game alongside our svg animation. We will use it, as Chrome use theirs, for when the
//! browser is offline." The page is Particle Rex (`tools/ios/pages/particle-rex`), which the app
//! bundles as the resource folder `particle-rex`.
//!
//! The engine decides when the page is shown (`navigationFailure`, `WebShell.navigationOffline`)
//! and what its document needs (`inspect`, `fontFaces`). This module only gives bytes: the
//! document source, and the files of the folder at the addresses under the page's address
//! (`foafnaut://offline/fonts/silkscreen.css`). A file is given only when it was in the folder
//! when the app set it (a fixed list of relative names); no other path is read.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Instant;

use bubblepop_native_core::loading::Fetched;

use crate::Result;
use crate::subresources::Transport;

/// The address of the page (`WebShell.offlinePageURL`); the engine answers it in
/// `navigationFailure` too.
pub(crate) const OFFLINE_URL: &str = "foafnaut://offline";

/// The limit of one file of the folder (the game is about 165 kB, a font about 8 kB).
const MAX_FILE: u64 = 4 * 1024 * 1024;

/// The offline page: its HTML source and the other files of its folder.
#[derive(Debug)]
pub(crate) struct OfflinePage {
    source: String,
    /// Relative name (`fonts/silkscreen.css`) to file, for the files of the folder and of its
    /// direct subfolders.
    files: BTreeMap<String, PathBuf>,
}

impl OfflinePage {
    /// Reads `index.html` of `dir` and lists the other files of `dir` and of its direct
    /// subfolders.
    pub fn open(dir: &Path) -> Result<Self> {
        let index = dir.join("index.html");
        if std::fs::metadata(&index)?.len() > MAX_FILE {
            return Err("the offline page is too large".into());
        }
        let source = std::fs::read_to_string(&index)?;
        let mut files = BTreeMap::new();
        for entry in std::fs::read_dir(dir)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            let Some(name) = entry.file_name().to_str().map(str::to_owned) else { continue };
            if kind.is_file() && name != "index.html" {
                files.insert(name, entry.path());
            } else if kind.is_dir() {
                for inner in std::fs::read_dir(entry.path())? {
                    let inner = inner?;
                    if !inner.file_type()?.is_file() {
                        continue;
                    }
                    if let Some(file) = inner.file_name().to_str() {
                        files.insert(format!("{name}/{file}"), inner.path());
                    }
                }
            }
        }
        Ok(Self { source, files })
    }

    /// A page from a source and no other file (tests).
    #[cfg(test)]
    pub fn from_source(source: &str) -> Self {
        Self { source: source.to_owned(), files: BTreeMap::new() }
    }

    pub fn source(&self) -> &str {
        &self.source
    }

    /// The file at `url` (an address under `OFFLINE_URL/`, with no query or fragment), with the
    /// media type of its name. Err for any other address.
    pub fn fetch(&self, url: &str) -> Result<Fetched> {
        let name = url
            .strip_prefix(OFFLINE_URL)
            .and_then(|rest| rest.strip_prefix('/'))
            .ok_or_else(|| format!("not a file of the offline page: {url}"))?;
        let name = name.split(['?', '#']).next().unwrap_or_default();
        let path = self
            .files
            .get(name)
            .ok_or_else(|| format!("the offline page has no file {name}"))?;
        if std::fs::metadata(path)?.len() > MAX_FILE {
            return Err(format!("the offline page file {name} is too large").into());
        }
        let content_type = match name.rsplit_once('.').map(|(_, extension)| extension) {
            Some("css") => "text/css",
            Some("woff2") => "font/woff2",
            Some("woff") => "font/woff",
            Some("ttf") => "font/ttf",
            Some("png") => "image/png",
            Some("js") => "text/javascript",
            Some("txt") => "text/plain",
            _ => "application/octet-stream",
        };
        Ok(Fetched {
            url: format!("{OFFLINE_URL}/{name}"),
            content_type: content_type.to_owned(),
            headers: Vec::new(),
            bytes: std::fs::read(path)?,
        })
    }
}

/// The transfers of `subresources::load` for the offline page: the files of the folder, and the
/// engine's decode, image and font calls of `inner`.
pub(crate) struct Bundled<'a, T> {
    pub page: &'a OfflinePage,
    pub inner: T,
}

impl<Q, T: Transport<Q>> Transport<Q> for Bundled<'_, T> {
    fn fetch(&mut self, _: &mut Q, _: &str, url: &str, _: &str, limit: usize, _: Instant)
    -> Result<Fetched> {
        let fetched = self.page.fetch(url)?;
        if fetched.bytes.len() > limit {
            return Err("offline page file exceeds the limit".into());
        }
        Ok(fetched)
    }

    fn decode(&mut self, bytes: &[u8], content_type: &str, encoding: &str, kind: &str)
    -> Result<String> {
        self.inner.decode(bytes, content_type, encoding, kind)
    }

    fn image(&mut self, page: &mut Q, bytes: &[u8], key: &str, sha256: &str) -> Result<()> {
        self.inner.image(page, bytes, key, sha256)
    }

    fn font(&mut self, page: &mut Q, bytes: &[u8], sha256: &str) -> Result<()> {
        self.inner.font(page, bytes, sha256)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder() -> Result<PathBuf> {
        let dir = std::env::temp_dir().join(format!("offline-page-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("fonts"))?;
        std::fs::write(dir.join("index.html"), "<link rel=stylesheet href=fonts/a.css><p>rex")?;
        std::fs::write(dir.join("fonts/a.css"), "@font-face{src:url(a.woff2)}")?;
        std::fs::write(dir.join("fonts/a.woff2"), [119u8, 79, 70, 50])?;
        Ok(dir)
    }

    #[test]
    fn the_folder_files_are_given_at_their_addresses_and_no_other_path() -> Result<()> {
        let dir = folder()?;
        let page = OfflinePage::open(&dir)?;
        assert!(page.source().contains("rex"));
        let css = page.fetch("foafnaut://offline/fonts/a.css")?;
        assert_eq!(css.content_type, "text/css");
        assert_eq!(css.url, "foafnaut://offline/fonts/a.css");
        let font = page.fetch("foafnaut://offline/fonts/a.woff2?v=1")?;
        assert_eq!((font.content_type.as_str(), font.bytes.len()), ("font/woff2", 4));
        for refused in [
            "foafnaut://offline/fonts/../index.html",
            "foafnaut://offline/../etc/passwd",
            "foafnaut://offline/index.html",
            "https://example.org/fonts/a.css",
            "foafnaut://offlinex/fonts/a.css",
        ] {
            assert!(page.fetch(refused).is_err(), "{refused}");
        }
        std::fs::remove_dir_all(dir)?;
        Ok(())
    }
}
