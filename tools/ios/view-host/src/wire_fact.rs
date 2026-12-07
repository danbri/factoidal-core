//! The host's facts about a network wire that failed before an HTTP response, for the engine's
//! `navigationFailure` (`WebShell.navigationTransport`, `WebShell.offlineTransports`;
//! https://github.com/danbri/factoidal-core/issues/1473). The host names what the operating
//! system said; the engine decides what the failure means (offline page or failed load).
//!
//! On 2026-12-07 the owner turned off Wi-Fi and cellular on the iPhone and opened w3.org: the
//! browser showed "Load failed", not the offline page. Rust's standard library gives some socket
//! errors of Darwin as `ErrorKind::Uncategorized` (for example `EHOSTDOWN`) and every resolver
//! failure that is not a wire of its own as `Uncategorized` with the text "failed to lookup
//! address information". This module gives the kind and also the raw error number, so the
//! engine can class a number that the kind does not name; and the console line of each failure
//! names both (`bubblepopNetwork` `wireFailed`).

use std::io::ErrorKind;

/// The family of the error numbers that this build gives (`os` of `navigationFailure`):
/// `darwin` (iOS, macOS), `linux` (Linux, Android), else `other`.
pub(crate) const OS_FAMILY: &str = if cfg!(target_vendor = "apple") {
    "darwin"
} else if cfg!(any(target_os = "linux", target_os = "android")) {
    "linux"
} else {
    "other"
};

/// What the host knows of one failed wire: the named fact, and the raw error number of the
/// operating system when there is one (0 for none).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WireFact {
    pub fact: &'static str,
    pub errno: i32,
}

/// The text that Rust's standard library gives a `getaddrinfo` failure (`cvt_gai`). Its kind is
/// `Uncategorized`, and it has no raw error number (EAI_NONAME, EAI_AGAIN and EAI_NODATA are
/// resolver codes, not error numbers).
const RESOLVER_TEXT: &str = "failed to lookup address information";

/// The fact of a failed wire. `resolve`: the wire was the engine's DNS step. `is_tls`: the error
/// (or an error inside it) is a TLS refusal (`rustls::Error`; the caller checks the type, so this
/// module needs no TLS crate).
pub(crate) fn wire_fact(
    resolve: bool,
    error: &(dyn std::error::Error + 'static),
    is_tls: impl Fn(&(dyn std::error::Error + 'static)) -> bool,
) -> WireFact {
    let io = io_error(error);
    let errno = io.and_then(std::io::Error::raw_os_error).unwrap_or(0);
    if resolve {
        return WireFact { fact: "dns", errno };
    }
    let mut source: Option<&(dyn std::error::Error + 'static)> = Some(error);
    while let Some(inner) = source {
        if is_tls(inner) {
            return WireFact { fact: "tls", errno };
        }
        source = inner.source().or_else(|| {
            inner.downcast_ref::<std::io::Error>().and_then(|io| io.get_ref()).map(|e| e as _)
        });
    }
    let Some(io) = io else {
        return WireFact { fact: if error.to_string().contains(RESOLVER_TEXT) { "dns" } else { "other" }, errno };
    };
    if io.to_string().contains(RESOLVER_TEXT) {
        return WireFact { fact: "dns", errno };
    }
    WireFact { fact: kind_fact(io.kind()), errno }
}

/// The `std::io::Error` of `error`, or of an error inside it whose kind says more (a timeout
/// that `socket_timeout` wraps keeps its own kind; the inner error keeps the raw number).
fn io_error<'e>(error: &'e (dyn std::error::Error + 'static)) -> Option<&'e std::io::Error> {
    let outer = error.downcast_ref::<std::io::Error>()?;
    match outer.get_ref().and_then(|inner| inner.downcast_ref::<std::io::Error>()) {
        Some(inner) if outer.raw_os_error().is_none() && inner.raw_os_error().is_some() => Some(inner),
        _ => Some(outer),
    }
}

/// The named fact of an error kind of Rust's standard library. `Uncategorized` and `Other` are
/// `other`: the engine then reads the raw number.
pub(crate) fn kind_fact(kind: ErrorKind) -> &'static str {
    match kind {
        ErrorKind::ConnectionRefused => "refused",
        ErrorKind::ConnectionReset
        | ErrorKind::ConnectionAborted
        | ErrorKind::BrokenPipe
        | ErrorKind::NotConnected
        | ErrorKind::UnexpectedEof => "reset",
        ErrorKind::TimedOut | ErrorKind::WouldBlock => "timeout",
        ErrorKind::NetworkUnreachable
        | ErrorKind::HostUnreachable
        | ErrorKind::NetworkDown
        | ErrorKind::AddrNotAvailable => "unreachable",
        ErrorKind::InvalidData | ErrorKind::InvalidInput => "protocol",
        _ => "other",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io;

    fn no_tls(_: &(dyn std::error::Error + 'static)) -> bool {
        false
    }

    fn fact(error: io::Error, resolve: bool) -> WireFact {
        wire_fact(resolve, &error, no_tls)
    }

    #[test]
    fn a_resolver_failure_is_dns_in_each_form() {
        // The engine's DNS wire: dns, whatever the error.
        let text = io::Error::new(io::ErrorKind::Other,
            "failed to lookup address information: nodename nor servname provided, or not known");
        assert_eq!(fact(text, true).fact, "dns");
        // The same text on a connect wire (a resolver inside the connect step): dns.
        for detail in ["nodename nor servname provided, or not known", // EAI_NONAME, Darwin
            "Temporary failure in name resolution", // EAI_AGAIN, Linux
            "No address associated with hostname"] { // EAI_NODATA, Linux
            let error = io::Error::other(format!("{RESOLVER_TEXT}: {detail}"));
            assert_eq!(fact(error, false), WireFact { fact: "dns", errno: 0 }, "{detail}");
        }
    }

    #[test]
    fn the_raw_number_goes_with_the_fact() {
        // A number of this build's operating system: its kind and the number itself.
        let refused = io::Error::from(io::ErrorKind::ConnectionRefused);
        assert_eq!(fact(refused, false).fact, "refused");
        let unreachable = if OS_FAMILY == "darwin" { 51 } else { 101 }; // ENETUNREACH
        let error = io::Error::from_raw_os_error(unreachable);
        assert_eq!(fact(error, false), WireFact { fact: "unreachable", errno: unreachable });
        // EHOSTDOWN: Rust gives Uncategorized; the fact is other and the engine reads the number.
        let down = if OS_FAMILY == "darwin" { 64 } else { 112 };
        let error = io::Error::from_raw_os_error(down);
        assert_eq!(fact(error, false), WireFact { fact: "other", errno: down });
    }

    #[test]
    fn a_wrapped_timeout_keeps_its_kind_and_the_inner_number() {
        let inner = io::Error::from_raw_os_error(if OS_FAMILY == "darwin" { 35 } else { 11 });
        let wrapped = io::Error::new(io::ErrorKind::TimedOut, inner);
        let got = fact(wrapped, false);
        assert_eq!(got.fact, "timeout");
        assert_ne!(got.errno, 0);
    }

    #[test]
    fn a_tls_error_inside_is_tls() {
        #[derive(Debug)]
        struct Tls;
        impl std::fmt::Display for Tls {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("certificate refused")
            }
        }
        impl std::error::Error for Tls {}
        let error = io::Error::new(io::ErrorKind::InvalidData, Tls);
        let got = wire_fact(false, &error, |e| e.downcast_ref::<Tls>().is_some());
        assert_eq!(got.fact, "tls");
    }

    #[test]
    fn an_error_that_is_not_io_is_other() {
        let error: Box<dyn std::error::Error> = "HTTP socket worker is busy".into();
        assert_eq!(wire_fact(false, error.as_ref(), no_tls), WireFact { fact: "other", errno: 0 });
    }
}
