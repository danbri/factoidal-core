# Deno-free desktop navigation

The Apple Silicon and Linux prototype remains an optional build alongside
Deno. The next cutover milestone is a packaged app that opens HTTPS, visibly
renders an external stylesheet and image, follows a link and restores the
first page with Back. Keep the Deno build option through the migration.

The Rust host now starts Lean's existing `navigation` operation and gets a
resolve-only or HTTP wire back. It returns all addresses supplied by the
resolver. Lean chooses the allowed address and decides whether to follow
each redirect. Libcurl pins the connection to that address, keeps TLS
hostname verification on the URL authority, and returns the response
without following redirects. Direct transfers currently support GET.

On Apple Silicon, the verified engine at `5364aadfd4ef` followed an HTTPS
redirect to `https://httpbin.org/html`. The engine returned a scene with
121,948 floats. The native transport tests pinned a synthetic hostname
to a loopback listener and returned its 302 intact, and refused wires
without the matching endpoint. These were runtime checks. No Lean proof
changed. The local-file and embedded-fixture paths do no network work.

The first checkpoint loads the initial document. Fetching resources
listed by the engine, linking and Back, moving loads off the window
thread and verifying the packaged flow on Linux are pending.
