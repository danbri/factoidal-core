//! The source of TLS trust anchors on iOS (owner, 2026-12-06, answer "2A with B also implemented
//! and selectable in Settings"; https://github.com/danbri/factoidal-core/issues/1473).
//!
//! A (default): `rustls-platform-verifier`, which asks Apple's SecTrust and the system trust
//! store (on Android: the system trust store directory, `android_roots`). B: `webpki-roots`,
//! the Mozilla root list compiled into the app. `rustls-native-certs` finds no roots on iOS
//! (its `unix, not macos` branch reads OpenSSL file paths).
//!
//! The app chooses with the launch argument `-BubblePopTlsRoots platform|webpki`
//! (`bpk_view_set_tls_roots`) before the first network load. The TLS client configuration is
//! made once (`tls.rs` `client_config`), so a later change has no effect until the app starts
//! again. Settings saves the choice (`WebState.Settings.tlsRoots`, `foafnaut://tls-roots/NAME`);
//! the host applies the saved choice at the next start, unless the launch argument chose.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};

use rustls::crypto::CryptoProvider;
use rustls::{ClientConfig, RootCertStore};

const PLATFORM: u8 = 0;
const WEBPKI: u8 = 1;

static SOURCE: AtomicU8 = AtomicU8::new(PLATFORM);
static USED: AtomicBool = AtomicBool::new(false);

/// The source names of the launch argument.
pub(crate) fn parse(name: &str) -> Option<u8> {
    match name {
        "platform" => Some(PLATFORM),
        "webpki" => Some(WEBPKI),
        _ => None,
    }
}

pub(crate) fn name(source: u8) -> &'static str {
    if source == WEBPKI { "webpki" } else { "platform" }
}

/// Sets the source. Answers false when a TLS configuration was already made (no change then).
pub(crate) fn set(source: u8) -> bool {
    if USED.load(Ordering::SeqCst) {
        return false;
    }
    SOURCE.store(source, Ordering::SeqCst);
    true
}

/// The launch argument chose the source (`bpk_view_set_tls_roots`): the saved Settings choice
/// is then not applied.
static EXPLICIT: AtomicBool = AtomicBool::new(false);

pub(crate) fn mark_explicit() {
    EXPLICIT.store(true, Ordering::SeqCst);
}

pub(crate) fn explicit() -> bool {
    EXPLICIT.load(Ordering::SeqCst)
}

pub(crate) fn current() -> u8 {
    SOURCE.load(Ordering::SeqCst)
}

/// The client configuration with the chosen trust anchors (ALPN and resumption: `tls.rs`).
pub(crate) fn client_config(provider: Arc<CryptoProvider>) -> Result<ClientConfig, rustls::Error> {
    USED.store(true, Ordering::SeqCst);
    let source = current();
    eprintln!("{{\"bubblepopTls\":{{\"roots\":\"{}\"}}}}", name(source));
    let builder = ClientConfig::builder_with_provider(Arc::clone(&provider))
        .with_safe_default_protocol_versions()?;
    if source == WEBPKI {
        let roots = RootCertStore {
            roots: webpki_roots::TLS_SERVER_ROOTS.to_vec(),
        };
        return Ok(builder.with_root_certificates(roots).with_no_client_auth());
    }
    platform(builder, provider)
}

#[cfg(target_os = "ios")]
fn platform(
    builder: rustls::ConfigBuilder<ClientConfig, rustls::WantsVerifier>,
    provider: Arc<CryptoProvider>,
) -> Result<ClientConfig, rustls::Error> {
    let verifier = rustls_platform_verifier::Verifier::new(provider)?;
    Ok(builder
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(verifier))
        .with_no_client_auth())
}

/// Android: the system trust store, read from its directory of PEM files. Android 14 and later
/// take the roots from the Conscrypt module (`/apex/com.android.conscrypt/cacerts`), earlier
/// versions from `/system/etc/security/cacerts` (Android source, `TrustedCertificateStore`).
/// Roots that the person added or turned off in the system settings are not read: those files
/// are not readable by an app (`/data/misc/user/0`). Issue 1495, stage 3.
#[cfg(target_os = "android")]
const ANDROID_ROOT_DIRS: [&str; 2] = ["/apex/com.android.conscrypt/cacerts", "/system/etc/security/cacerts"];

#[cfg(target_os = "android")]
fn platform(
    builder: rustls::ConfigBuilder<ClientConfig, rustls::WantsVerifier>,
    _: Arc<CryptoProvider>,
) -> Result<ClientConfig, rustls::Error> {
    let (dir, roots) = android_roots(&ANDROID_ROOT_DIRS);
    eprintln!("{{\"bubblepopTls\":{{\"roots\":\"platform\",\"dir\":\"{dir}\",\"count\":{}}}}}", roots.len());
    if roots.is_empty() {
        return Err(rustls::Error::General(
            "no system trust anchors found (choose the Mozilla roots in Settings)".to_owned(),
        ));
    }
    Ok(builder.with_root_certificates(roots).with_no_client_auth())
}

/// The roots of the first directory that has any (PEM files, one certificate each).
#[cfg(any(target_os = "android", test))]
fn android_roots(dirs: &[&str]) -> (String, RootCertStore) {
    use rustls::pki_types::CertificateDer;
    use rustls::pki_types::pem::PemObject;
    for dir in dirs {
        let Ok(entries) = std::fs::read_dir(dir) else { continue };
        let mut certificates = Vec::new();
        for entry in entries.flatten() {
            let Ok(bytes) = std::fs::read(entry.path()) else { continue };
            if let Ok(certificate) = CertificateDer::from_pem_slice(&bytes) {
                certificates.push(certificate);
            }
        }
        let mut roots = RootCertStore::empty();
        roots.add_parsable_certificates(certificates);
        if !roots.is_empty() {
            return ((*dir).to_owned(), roots);
        }
    }
    (String::new(), RootCertStore::empty())
}

/// The platform verifier is wired for iOS and Android only; other targets of this crate are tests.
#[cfg(not(any(target_os = "ios", target_os = "android")))]
fn platform(
    _: rustls::ConfigBuilder<ClientConfig, rustls::WantsVerifier>,
    _: Arc<CryptoProvider>,
) -> Result<ClientConfig, rustls::Error> {
    Err(rustls::Error::General(
        "the platform TLS verifier is wired for iOS and Android only".to_owned(),
    ))
}
