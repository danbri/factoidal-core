# External web fonts in the desktop hosts

Lean inspection can include a `mayHaveWebFonts` hint computed from the
inline HTML or SVG sheet text and any sheets already supplied by the
host. It uses the existing CSS reader's comment removal and case rules.
Lean's `fontFaces` operation determines the faces to load and supplies
each face's URLs in order. Its existing font loader validates the bytes
and holds the accepted faces.

The Rust host uses the engine's font subresource operation for pages
loaded over HTTP or HTTPS. It reuses the existing binary session font ABI
and sends the original URL and content digest with the render and page
script layout requests. It tries the supplied URLs in order and reuses
the result for each repeated URL. It bounds the transfer the same way
as the Deno host, with up to 8 MiB per font and 16 MiB of accepted font
bytes for a page. If a resource or its bytes are refused, the engine can
use the next source or a fallback family.

This Rust slice covers inline and linked sheets. Imported sheets and
local-file subresources need the corresponding Rust document loading
paths. Deno still supports its original paths, including imported
sheets, and now consumes the same hint instead of scanning CSS in the
host. With a legacy engine that supplies no hint, Deno can still ask
for faces after an existing stylesheet inspection.

Pages without a candidate font face use the existing inspections and
skip the extra font query, transfer and byte registration. For linked
sheets the Rust host reuses the inspection formerly made to count
scripts. The Lean theorem proves that sheet text without an at-sign
cannot set the hint. Lean guards exercise a comment-split, uppercase
at-rule, ordinary media CSS and matching words in ordinary page content.

The Rust transport test suite passed on this Mac. The packaged-engine
test requires the matching engine. The Deno document module type check
passed. Displayed font pixels and before/after load timings need the
matched engine build.
