# Browser form POST in BubbleWrap

Lean's form plan produces the method, body, content type and browsing target.
The native route admits POST for a network document and retains the existing
activation and slot limits for opening a tab. Its reply carries the already
encoded body as Base64. BubbleWrap passes the three fields into the existing
Lean navigation and streaming HTTP paths. Lean's navigation model owns
headers, transfer limits and redirects.

The changed WebRoute module and its guards passed Lean 4.33.1 under the
shared build lock. `WebRoute.nativeFormDestination_post_page` shows that a POST
cannot become a built-in page action. Its axiom report lists `propext`.
Clippy and the streaming test passed. Against the signed 0.39.0 renderer,
the test server saw the exact URL-encoded POST body and then a 303 redirected
GET with an empty body and no content type. The native shell routing probe
requires a freshly rebuilt engine, because the published route refused POST.

A saved history entry is still a URL. Back and Reload do not automatically
resubmit the form. File controls and multipart file bytes need their own
acceptance.
