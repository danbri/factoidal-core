# Native download header authority

[Native host migration #1233](https://github.com/danbri/factoidal-core/issues/1233)

Both native HTTP paths already pass the final response's ordered fields
to Lean. With the native flag, the navigation reply now includes a compact
download effect on the final response alone. Lean derives the effect from
the same decoded header sequence. The host consumes it before streaming a
body to a file or returning a document. Buffered and streamed navigation
require no second request or re-encoding of headers. The standalone scalar
download operation and the ordinary unflagged navigation reply are preserved.

Lean treats field names case-insensitively. Repeated Content-Disposition
fields are ambiguous and treated as absent, so the existing MIME and
URL-based handling applies. Error pages still display, and unsupported
statuses still produce a refusal. A single field retains the previous
attachment and filename rules. [RFC 6266 §3](https://www.rfc-editor.org/rfc/rfc6266#section-3)
· [RFC 9110 §5.3](https://www.rfc-editor.org/rfc/rfc9110#section-5.3)

Lean checked the complete networking module. Its single-field refinement
and repeated-field equivalence theorems use only the standard axioms.
The exact navigation wire passed guards for missing, single, repeated,
error-page, unsupported and redirect responses, and existing callers.
The buffered fixture checks both orders of conflicting fields and URL
filenames for binary MIME. The streamed fixture checks that HTML returns
its original bytes and leaves the download directory unchanged. These two
installed replays await a matching engine. Formatting, Clippy and the
ordinary Rust tests use the existing build cache.
