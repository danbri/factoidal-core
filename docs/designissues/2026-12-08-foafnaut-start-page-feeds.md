# Foafnaut start page and feeds (2026-12-08)

Owner, 2026-12-08, verbatim: "Also we need a start page - i can't watch that animation every time
we browse. Maybe rss feeds widget in new tabs page?"

Tracking: https://github.com/danbri/factoidal-core/issues/1524 (start page and feeds).

## 1. The first page

- iOS, Android and the desktop start on the new tab page, `foafnaut://newtab` (parity rule of
  2026-12-08). Lean decides it: op `appStartPage` (`WebDocument.lean`) answers `newtab`, or the
  page that the app bundles (`foafnaut://app/first`) when the launch asks for it.
- The ident animation stays reachable:
  - the link "Foafnaut ident" of the new tab page goes to `foafnaut://app/first`. The phones load
    their bundled `FirstPage.html`; the desktop loads the same file
    (`tools/ios/pages/foafnaut-ident-sound-noconv.html`, `native-desktop` `app_page`).
  - the launch option of the measured phone runs: iOS `-BubblePopStartPage bundled`
    (`Probe.m`, `BubblePopView.startOnBundledPage`, `bpk_view_set_browser(view, 2)`);
    `tools/ios/phone.sh run` and `runs` add it unless the run's arguments name a start page, so
    the phone runs keep measuring the ident page. Android: `--ei browser 2`.
  - `-BubblePopBrowser 0` (iOS) and `--ei browser 0` (Android) keep the plain ident page with no
    chrome, as before.
- Focus at start. On a phone the start keeps the focus on the page: the on-screen keyboard would
  cover half of the start page (a difference that the physical form of the device needs). The view
  host opens the browser with `Browser::open_as(.., app_start)`, which sends `appStart` and
  `screenKeyboard` (`Host::SCREEN_KEYBOARD`, true for the iOS and Android host) to
  `shellCommitFocus`. The desktop focuses the address field on a new tab page, as Firefox does.

## 2. Feeds

Module: `labs/demos/foafnaut/WebFeeds.lean` (lab module before `WebState`).

- Parse. RSS 2.0 (`rss/channel/item`: `title`, `link`, `pubDate` as RFC 822 with four-digit
  years) and Atom 1.0 (RFC 4287: `feed/entry` in `http://www.w3.org/2005/Atom`; `title`, a title
  of type `html` as text; the `link` with no `rel` or `rel="alternate"`; `updated`, else
  `published`). The bytes go to `XML.parseXMLBytes` (the encoding from the bytes, XML 1.0 §4.3.3),
  then the namespace layer (`XML.namespaceView`). A document that is not well-formed, or is neither
  vocabulary, is refused with a reason ("not a feed: ..."). Links are resolved against the feed's
  final URL; a link that is not `http` or `https` is dropped (the title is shown with no link).
  Items are sorted newest first by day; 5 are kept. `#guard`s: an RSS fixture, an Atom fixture,
  malformed XML, HTML, Atom with no namespace, RSS with no channel, a prefixed Atom root.
- Fetch. Each feed URL is one top-level GET of `Net.Navigation` (`start`, `answer`): the scheme,
  special-purpose address, DNS pin and redirect rules of page loads (`Net.PageFetch`), with no
  cookie (`omitCredentials`) and `Sec-Fetch-Mode: navigate`. Op `feedSync`: `begin` with the URLs,
  then `reply` with the host's answer to each wire. The state between steps is the list of answer
  heads of the feed in progress (no bodies); each step starts the navigation again and gives it the
  recorded answers (`replay`). So no transfer record is serialised, and the step is the same
  function as a page load's. Bounds: 20 feeds, 48 steps a feed, the carrier's 4 MiB a response.
- Host. `native-core/src/feeds.rs`: `run_sync` (the loop of one fetch, as `pod::run_sync`) and
  `FeedHost::tick` (ask the profile `feedsDue`, run the fetch on its own thread with the platform's
  runner, give the result to `feedsSettle`). The runner carries each wire with the carrier of the
  pod sync (`native-desktop/src/pod_carrier.rs` `carry_feeds`: socket worker, HTTP/1.1 and HTTP/2
  codec, the TLS stream and trust anchors of page loads). iOS and Android tick it in
  `bpk_view_poll_pod` (every 0.5 s of the display link); the desktop in its pod tick.
- When. A feed is due when it was never checked or was checked 30 minutes ago or more
  (`WebFeeds.refreshAfter`), after a failure too.
- Show. The new tab page has a "Feeds" card at the marker `<!-- foafnaut:feeds -->` of
  `pages/newtab.html`: per feed its name (the list's name, else the feed's title, else the host),
  its items (title as a link, source, date), and a state line for a feed whose last fetch failed:
  `W3C News: not reachable (HTTP 404)`, `NAME: not a feed: ...`, `NAME: not loaded yet`. Items of an
  earlier good fetch stay with the state line.
- Cache and refresh. The page is made from the cache at once (`stateProfile` `newTabPage`); when a
  fetch ends and the shown page is the new tab page, the host draws it again from the new cache
  (iOS and Android: `bpk_view_poll_pod` answers `INPUT_NAVIGATED` and the view takes the document;
  desktop: the tab's HTML is replaced). Before it does, the host asks the page's script session
  `scriptSession` `replaceCheck`. While the page holds the person's input (the focus is in a text
  control or an editing host, or an `input` has a non-empty dirty value: `WebScripts.holdsUserInput`)
  Lean answers `{"replace":false,"reason":"the page holds the person's input"}`; the host keeps the
  new page and asks again at its next pod tick (0.5 s), and drops it when another page is shown.
  Theorem `WebScripts.replaceAnswer_holds`. Until 2026-12-08 the page was replaced at once and the
  text typed in a search form was lost.
- Tor mode. The carrier of feeds and pod syncs (`pod_carrier.rs`) has no Tor route, and the HTTP/1
  binding refuses a wire marked `tor`. So each `feedSync` and `podSync` request has `tor`, the host's
  Tor mode (`pod_carrier::tor_mode`; false in the Rust hosts today, whose Settings say "Tor is off in
  this build"). With `tor: true` Lean makes no wire: each feed gets the state "not fetched while Tor
  is on" (line `W3C News: not fetched while Tor is on`; the last good items stay), and a pod sync
  ends with the fact "not made while Tor is on" (queued changes stay). Theorems
  `WebFeeds.syncOp_tor_no_wire` and `WebPod.stepOut_tor_no_wire`. A direct fetch would show the
  person's IP address to the feed server or the pod. When a host gets a Tor client, feeds and pod
  syncs can go through it as page loads do; until then they are refused.

## 3. Profile resources

- `/foafnaut/feeds.jsonld`: the list, a schema.org `ItemList` whose `itemListElement`s are
  `DataFeed`s (`url`, optional `name`), with `dateModified`. Kind `feeds`; it syncs
  (`WebState.syncs`) and, with a pod address, it lives in the pod as bookmarks and history do
  (`podKind`): the pod `load` reads it (`WebPod.begin`), a change is queued and flushed at once.
  Two copies merge by last writer (`dateModified`). With no resource the list is the defaults; an
  empty list resource is an empty list.
- `/foafnaut/feed-cache.jsonld`: the last good items, the state and the times of each feed. Kind
  `feedCache`; local to the device, never synced.
- Settings, "Feeds": each feed with a Remove button (`unfeed=URL`) and an Add field (`feed=URL`),
  GET forms to `foafnaut://settings`. `WebFeeds.settingsForm` takes them only from the committed
  Settings page (theorem `settingsForm_untrusted`), as `WebRoute.storageRootForm` does; the route
  is a profile preference (`feedAdd`, `feedRemove`). A new URL must be absolute `http` or `https`,
  at most 2,048 characters; at most 20 feeds.

## 4. Default feeds

Coordinator's choice, 2026-12-08; the owner can change them in Settings:

| Feed | URL | Check, 2026-12-08 |
| --- | --- | --- |
| W3C News | https://www.w3.org/news/feed/ | 200 `application/rss+xml`, 48,503 bytes; RSS 2.0, 5 items parsed |
| Hacker News | https://hnrss.org/frontpage | 200 `application/xml`, 21,701 bytes; RSS 2.0, 5 items parsed |

## 5. Tests

- `#guard`s in `WebFeeds.lean` (parse, dates, due, settle, the section, the Settings form, two
  `feedSync` runs: a redirect, a 404, a special-purpose address), `WebState.lean` (list, add,
  remove, settle, the page from the cache), `WebPod.lean` (the load reads the list).
- `tools/ios/test_start_page_feeds.py --lib <libweb-render.so>`: the engine requests of the hosts,
  with fixture answers (no network).
- `native-core` `feeds` unit tests; `browser_host` test
  `the_app_starts_on_the_new_tab_page_and_keeps_the_bundled_page` (`test_start_request.py --runtime`);
  `tools/ios/test_phone.py` (the launch line of `phone.sh run`).

## 6. Not done

Each is in https://github.com/danbri/factoidal-core/issues/1524:

- Not built or run on a phone; the Objective-C is not compiled on the Mac.
- Feeds and pod syncs through Tor: refused in Tor mode (section 2), not sent through a Tor route.
- No conditional GET; RSS 1.0 and JSON Feed are refused (expected failure in
  `test_start_page_feeds.py`); the Hub new tab page has no feeds.
