# Native download header authority

[Native host migration #1233](https://github.com/danbri/factoidal-core/issues/1233)

Both native HTTP body paths give the ordered fields of the final response
and its status to the same Lean download operation. The host handles the
body and file effects from the result. Lean treats the field name
case-insensitively. Repeated Content-Disposition fields are ambiguous and
treated as absent, so the existing MIME and URL-based handling applies.
Error pages still display. A single field retains the previous attachment
and filename rules. [RFC 6266 §3](https://www.rfc-editor.org/rfc/rfc6266#section-3)
· [RFC 9110 §5.3](https://www.rfc-editor.org/rfc/rfc9110#section-5.3)
The existing scalar request is available to its other callers.

Lean checked the complete networking module. Its single-field refinement
and repeated-field equivalence theorems use only the standard axioms. The extracted
wire branch passed guards for legacy, absent, single, repeated, malformed
and error-page inputs. The buffered fixture checks both orders of conflicting
fields and checks that the URL supplies the name when MIME still requires a
download. The streamed fixture displays the original HTML bytes without
altering the download directory. These two installed replays await an engine containing
the new operation. Formatting, Clippy and the ordinary Rust tests use the
existing build cache.

The ordinary navigation and download decision both receive the bounded
header sequence. Body bytes stay on the existing path. Exact package timing
has not yet been measured.
