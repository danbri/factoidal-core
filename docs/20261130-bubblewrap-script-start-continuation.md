# Native script start continuation

The signed c3a63f0d7 Apple Silicon package reproduced the GOV.UK startup
failure with an intact archive checksum list and app signature. The rejected
Lean answer had three fields, `session`, `nextSession` and `netSync`. The
pending request was a resolver operation. Its empty method is the shape
defined by Lean's `Net.PageFetch.Transfer.resolveWire`.

BubbleWrap now answers that suspended startup with `syncAnswer` and status
zero. This is the existing engine transport-failure convention. DNS and
network transport are absent from the continuation. The adapter requires
the declared wire shape and stable session and allows at most 64 replies.
Normal completed turns still pass the same strict validation. A mixture of
continuation and completed-turn fields remains an error. No page source,
headers or network payload are logged by the repair.

The isolated host from 067fb506d, with the verified c3a63f0d7 renderer,
returned the following headless results:

| Site | Exit | Scene floats | Stylesheets | External classic-script resources | Images |
| --- | --- | --- | --- | --- | --- |
| GOV.UK | 0 | 757,800 | 2 | 2 | 4 |
| W3C | 0 | 244,144 | 3 | 1 | 9 |
| Hacker News | 0 | 246,188 | 1 | 1 | 2 |

The GOV.UK result held zero script diagnostics after the decline. This is a
rendering check for a page that can continue without the external module.
Actual module loading still needs the native adapter to carry Lean's
resolver and pinned HTTP/TLS wires and return status, headers, bytes and
addresses to the loader. Redirect and CORS decisions stay in Lean. The
independent queue of asynchronous page network requests remains follow-up
work.

All 25 Rust unit tests and Clippy passed. The regressions cover resolver and transfer reply shapes, malformed or
mixed envelopes, changed session IDs and the continuation bound. The
packaged-engine regression also passed against c3. It starts a controlled local fixture with an
unavailable module, explicitly declines the suspended request, and verifies
that a classic script runs and the final scene renders.
