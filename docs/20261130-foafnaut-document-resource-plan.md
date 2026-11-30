# Foafnaut document resources, 30 November 2026

The Deno desktop host now asks the existing built-in subresource engine for
classic script transfers over direct and Tor routes. Both paths use the script
destination, so the built-in engine controls mixed content, DNS pinning,
redirects, MIME and nosniff. The existing local-file read is available to
local documents. A network script on an older engine that lacks the
subresource operation is refused. Inline scripts make no subresource call.

The host preserves the bytes the subresource answers and currently decodes
classic script text as UTF-8. Deciding the classic script encoding in Lean
from the response's content type and BOM is a separate resource seam. The
XSLT transfer has its own unresolved network admission path.

Deno type-checks passed for the desktop document and entry point. Two
focused host parity checks passed with the mock engine. They exercise the
engine wire sequence, a script refusal and refusal without an engine route.
The Lean subresource module's existing `start_wire`, `answer_wire` and
`start_mixed` theorems cover the engine's network decisions.
