# Opt-in HTTP streaming ABI

The streaming parser introduced in [the preceding checkpoint](20261130-client-h1-streaming-seam.md) can now supply raw effects through the same native HTTP bridge used for buffered exchanges.

| Effect | Metadata | Byte output | Continuation |
| --- | --- | --- | --- |
| Resolve | Host, port, request ID | Empty | None |
| Send | Lean-selected endpoint, TLS name, read limit, request ID | HTTP request bytes | Feed or EOF |
| Need bytes | Read limit and request ID | Empty | Feed or EOF |
| Headers | Final status, ordered header fields and request ID | Empty | Drain or drop |
| Body | Request ID | One nonempty chunk up to 64 KiB | Drain or drop |
| Complete | Request ID | Empty | None |

The C API adds `web_http1_stream_start` and `web_http1_stream_step` with receive, EOF and drain actions. The existing free function cancels an outstanding continuation and frees its Lean state. An invalid transition consumes the state. The Rust binding uses distinct owned input and drain types, validates reply ID, ordering and byte budgets, and frees the handle as soon as its owner is dropped. Socket closure is the transport owner's responsibility.

The streaming start uses the same Lean checks for the URL, resolver effect, port and pinned endpoint as the buffered start. The ABI exposes a header to the eventual Lean navigation consumer, including redirects and attachment fields. It makes no new routing or disposition decision in the C or Rust layers.

Verification includes the Lean sequencing propositions and transcript guards, the unchanged buffered C transcript against a focused Lean link, an independent streaming C transcript, and a Rust fixture against the focused library. The browser uses the buffered path at this checkpoint. The integrated streaming consumer, transactional download sink and Darwin package export list are future steps.
