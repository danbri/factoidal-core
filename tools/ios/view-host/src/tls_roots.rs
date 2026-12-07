//! The source of TLS trust anchors on iOS (owner, 2026-12-06, answer "2A with B also implemented
//! and selectable in Settings"; https://github.com/danbri/factoidal-core/issues/1473).
//!
//! A (default): `rustls-platform-verifier`, which asks Apple's SecTrust and the system trust
//! store. B: `webpki-roots`, the Mozilla root list compiled into the app. `rustls-native-certs`
//! finds no roots on iOS (its `unix, not macos` branch reads OpenSSL file paths).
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

/// The platform verifier is wired for iOS only; other targets of this crate are tests.
#[cfg(not(target_os = "ios"))]
fn platform(
    _: rustls::ConfigBuilder<ClientConfig, rustls::WantsVerifier>,
    _: Arc<CryptoProvider>,
) -> Result<ClientConfig, rustls::Error> {
    Err(rustls::Error::General(
        "the platform TLS verifier is wired for iOS only".to_owned(),
    ))
}
