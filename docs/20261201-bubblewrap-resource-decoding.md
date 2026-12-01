# Resource character decoding in Lean

The source of a linked stylesheet or classic script enters BubblePopKit as
bytes and a Content-Type field. Lean chooses the response character encoding,
gives a BOM precedence, and applies the CSS initial declaration or document
environment when applicable. BubbleWrap keeps the bounded fetch and passes
the resulting text into the existing source slots. A missing external script
goes through Lean's skip and error path, so a following script can still run.
JSON escaping carries NUL code points across the C string ABI.

The focused Lean 4.33.1 check passed nine guards. Theorems
`L4Factoidal.WHATWG.Encoding.Resource.fallback_of_transport` and
`decode_encoding_of_bom` checked with `propext`, `Classical.choice` and
`Quot.sound`. They establish selection precedence for the supported inputs.
Rust Clippy and C syntax checks passed. The new packaged probe exercises
NUL preservation plus a Windows-1252 script and a malformed sibling; it
requires a renderer rebuilt with the resource ABI.

CSS imports currently inherit the document encoding when the response has
no explicit encoding. Inheriting an importing sheet's selected encoding and
passing the legacy HTML script charset attribute remain follow-up work.
[CSS Syntax §3.2](https://www.w3.org/TR/css-syntax-3/#input-byte-stream)
· [HTML classic script fetch](https://html.spec.whatwg.org/multipage/webappapis.html#fetch-a-classic-script)
