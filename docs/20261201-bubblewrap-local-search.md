# Local address search in BubbleWrap

Words typed in the native address field take the existing Lean search route.
The search page gets the open-tab titles and URLs and, when enabled, a
read-only copy of the private profile snapshot. Lean selects the matching
tabs, bookmarks and saved visits, escapes the results and produces the page.
The search request makes no network transfer. Back and Reload recognise the
search URL through the existing built-in page classification.

The WebRoute and WebState modules and new guards passed with Lean 4.33.1
under the shared build lock. Clippy passed. The installed tests cover typed
address and history routing and matching profile results without a snapshot
rewrite. They await the source-matched renderer. Configured external search
engines and their settings controls are a separate migration item.
