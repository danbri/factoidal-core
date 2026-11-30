# Direct document navigation in the Deno desktop host

The ordinary HTTP and HTTPS document path uses `Net.Navigation`. The Deno
host sends the address, initiating document and form bytes to the engine. It
resolves names and sends each wire through the existing pinned transport. Lean
selects redirects and the method and headers of each hop. File documents
continue to use the file loader, and the Deno desktop remains available.

Each HTTP response is delivered to Lean as status and ordered fields before
the host reads its body. Distinct `Set-Cookie` values survive this boundary.
DNS and redirect replies carry no document bytes. The terminal body stays
within the lifetime of the transport lease while the host either reads at
most 16 MiB for a document or streams a download to a new file. A failed or
cancelled download removes its partial file. One ten-second deadline covers
the document's navigation, and the host cancels a live Lean navigation when
the user leaves it.

The Deno window serialises cookie-bearing Lean steps across its tabs. It
supplies the current jar rather than holding a copy for the length of a
transfer. `Net.Navigation` calls `Cookies.navCookie` with the current wire's
URL and method and the original initiator. It calls `Cookies.navSet` on each
direct HTTP response before constructing a redirect wire. The existing
`Cookies.sentNav_safe` and `Cookies.persistent_no_session` lemmas describe the
cookie selection and disk policy. The new `cookieWire_private`,
`cookieWire_reach` and `acceptCookies_tor` statements cover the wire and jar
adapter. Tor and DNS wires omit cookies. The host still lets Lean choose the
persistent subset for disk.

The transport tests exercise pinned HTTP and HTTPS, abort propagation,
separate cookie headers, the 17 MiB download and cancellation of a live
navigation. The existing Tor fixture checks routing. An Apple Silicon replay
with the earlier package's engine checked that a 303 changes form POST into
GET and a 307 preserves the body and Content-Type. The real engine Deno test
adds both cookies on the redirect, checks the exact next request and checks
that session cookies stay out of the persistent jar. The matched engine test,
Lean proof check and end-to-end timing comparison are pending.
