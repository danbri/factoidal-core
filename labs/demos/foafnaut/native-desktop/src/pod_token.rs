//! Where the desktop browser keeps the access token of the bookmarks pod
//! (https://github.com/danbri/factoidal-core/issues/1500).
//!
//! Lean chooses the store from the platform (`WebPod.tokenStore`, op `podTokenStore`): the macOS
//! Keychain on macOS (a generic password, service `org.factoidal.foafnaut.pod`, account
//! `access-token`), the same as the iOS app; on Linux a file of the profile directory
//! (`pod-token`, mode 0600, read only when it is private and regular), with the risk token
//! `Risk.podTokenInPlainFile`, the same as Android
//! (https://github.com/danbri/factoidal-core/issues/1504: no keyring code yet). Another platform
//! gets `keychain` from Lean and has no keychain code here: saving refuses. The token is never in
//! the profile snapshot, the pod copy or a log line.

use std::path::Path;

use bubblepop_native_core::profile_files::{read_snapshot, replace_snapshot};
use bubblepop_native_core::query::EngineQuery;
use serde_json::json;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// The platform name that Lean reads (`WebPod.tokenStore`, `podSettingsHTML`).
pub const PLATFORM: &str = if cfg!(target_os = "macos") {
    "macos"
} else if cfg!(target_os = "linux") {
    "linux"
} else {
    "other"
};

const FILE: &str = "pod-token";
#[cfg(target_os = "macos")]
const SERVICE: &str = "org.factoidal.foafnaut.pod";
#[cfg(target_os = "macos")]
const ACCOUNT: &str = "access-token";

/// The store that Lean chose for this platform: `keychain` or `file`. Lean's answer depends only
/// on the platform, so it is asked once for the process.
pub fn store(page: &mut impl EngineQuery) -> Result<String> {
    static STORE: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    if let Some(store) = STORE.get() {
        return Ok(store.clone());
    }
    let answer = page.call("", &json!({"op":"podTokenStore","platform":PLATFORM}), [1, 1])?;
    let store = answer["store"].as_str().ok_or("podTokenStore gave no store")?.to_owned();
    Ok(STORE.get_or_init(|| store).clone())
}

/// Saves `token` in the store `store` ("" removes it). `directory` is the profile directory.
pub fn save(store: &str, directory: &Path, token: &str) -> Result<()> {
    match store {
        "file" => {
            if token.is_empty() {
                match std::fs::remove_file(directory.join(FILE)) {
                    Err(error) if error.kind() != std::io::ErrorKind::NotFound => Err(error.into()),
                    _ => Ok(()),
                }
            } else {
                replace_snapshot(directory, FILE, token)
            }
        }
        "keychain" => keychain_save(token),
        other => Err(format!("unknown pod token store {other}").into()),
    }
}

/// The saved token, if any, from the store `store`.
pub fn read(store: &str, directory: &Path) -> Option<String> {
    let token = match store {
        "file" => read_snapshot(&directory.join(FILE)).ok(),
        "keychain" => keychain_read(),
        _ => None,
    };
    token.filter(|token| !token.is_empty())
}

#[cfg(target_os = "macos")]
fn keychain_save(token: &str) -> Result<()> {
    use security_framework::passwords::{delete_generic_password, set_generic_password};
    if token.is_empty() {
        // An item that is not there is not an error.
        let _ = delete_generic_password(SERVICE, ACCOUNT);
        return Ok(());
    }
    Ok(set_generic_password(SERVICE, ACCOUNT, token.as_bytes())?)
}

#[cfg(target_os = "macos")]
fn keychain_read() -> Option<String> {
    let bytes = security_framework::passwords::get_generic_password(SERVICE, ACCOUNT).ok()?;
    String::from_utf8(bytes).ok()
}

#[cfg(not(target_os = "macos"))]
fn keychain_save(_: &str) -> Result<()> {
    Err("this desktop build has no keychain code: the pod token is not saved".into())
}

#[cfg(not(target_os = "macos"))]
fn keychain_read() -> Option<String> {
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{DirBuilderExt, PermissionsExt};

    #[test]
    fn a_file_token_is_private_and_removed_by_an_empty_save() -> Result<()> {
        let directory = std::env::temp_dir().join(format!("foafnaut-pod-token-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::DirBuilder::new().mode(0o700).create(&directory)?;
        assert_eq!(read("file", &directory), None);
        save("file", &directory, "s3cret")?;
        assert_eq!(std::fs::metadata(directory.join(FILE))?.permissions().mode() & 0o777, 0o600);
        assert_eq!(read("file", &directory).as_deref(), Some("s3cret"));
        save("file", &directory, "")?;
        assert_eq!(read("file", &directory), None);
        save("file", &directory, "")?;
        assert!(save("other", &directory, "x").is_err());
        std::fs::remove_dir_all(&directory)?;
        Ok(())
    }

    #[cfg(not(target_os = "macos"))]
    #[test]
    fn a_keychain_store_with_no_keychain_code_refuses() {
        assert!(save("keychain", Path::new("/nonexistent"), "x").is_err());
    }
}
