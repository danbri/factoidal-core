# Native Foafnaut tab favicons

The native tab strip uses the declared icon URL from Lean's document
inspection. Only an ordinary remote document in a window with tab chrome
can schedule the selected request. Its first successful page presentation
releases the icon job. An icon response cannot hold up that presentation.
A tab without a selected icon has no job, and the single-shot path creates
no tab. The existing selection also keeps pages without a declared icon
from making a fallback request.

The job runs the existing Lean `subresource` image transfer with the
65,536-byte icon limit. A lazy separate socket worker keeps the favicon
from occupying the document and stylesheet worker. Each effect has a
short-lived Lean transfer session, with the same engine-wide network
cookie state and the document URL as its initiating context. The active
document session is still available for rendering throughout the wait.

Lean's `iconPrepare` admits and formats the bytes. The host passes the
result to `WebShell` as metadata on the owning tab. A backing-scale change
prepares the same retained bytes at the new scale. Committing a replacement
document or closing its tab drops the previous icon and its pending
transfer. A failed or oversized resource leaves the default tab appearance.

The packaged renderer probe uses the signed Apple Silicon 0.39.0 engine
with the current host source. It checks Lean's choice of SVG over a
refused ICO declaration, the image transfer and prepared SVG, two
different icons through active-tab switching, and the effect each icon
has on Lean's rendered frame data. It also checks that a chromeless
preview and a page with no selected icon do not start a job, that an
oversized inline icon is refused, and that replacing one tab clears its
icon without altering its neighbour. The probe uses inline data and no
foreground window. A live HTTP icon request and screen capture on an
exact package from this branch remain to be checked. Script-driven
changes to icon declarations and local file favicons remain pending.
