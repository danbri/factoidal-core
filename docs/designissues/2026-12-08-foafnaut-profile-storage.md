# Foafnaut bookmarks and history: where they are stored (2026-12-08)

Owner, 2026-12-08, verbatim: "please clear up confusion (from a /btw thread) on whether locally
stored bookmarks/history in foafnaut (Android, iOS, anywhere...) is backed by a local LWS server,
and whether we bind that via http://127.0.0.1/ or other localhost/loopback addressing."

## Answer

No local LWS server runs, and nothing binds 127.0.0.1, `localhost` or another loopback address for
bookmarks or history. This holds on iOS, Android and the desktop.

1. The local store is one file. The engine (Lean, `WebState.profileTransaction`, op
   `stateProfile`) keeps each bookmark, each day of history and the settings as resources at fixed
   paths of the LWS pod layout (`/foafnaut/bookmarks/<FNV-1a of the URL>.jsonld`,
   `/foafnaut/history/<day>.jsonld`, `/foafnaut/settings.jsonld`), each a JSON-LD document with the
   schema.org vocabulary. The host writes the snapshot of those resources as one file
   (`profile.json`, format `foafnaut-profile-1`) in the app's private storage, and reads it back.
   The host never chooses a path or writes a document. Code: `tools/ios/view-host/src/profile.rs`
   (iOS and Android), `labs/demos/foafnaut/native-desktop/src/profile.rs` (desktop),
   `labs/demos/foafnaut/native-core/src/profile_files.rs` (atomic file replace).
   So the local store has the shape of a pod (paths and documents), but it is not served over HTTP.
2. With a pod address in Settings ("Bookmarks pod"), the bookmarks and history are the remote pod's.
   The device keeps a copy (`pod.json`, Lean's format `foafnaut-pod-1`); a change goes to the copy
   and is queued. Lean's LWS client (`WebPod.lean`) decides each request of a sync; the host carries
   each request through the socket and TLS code of page loads (`native-core/src/pod.rs`,
   `tools/ios/view-host/src/pod.rs`, `native-desktop/src/pod_carrier.rs`). This is an HTTP client
   to the remote pod. No listener is opened.
3. The access token is kept in the iOS Keychain, the macOS Keychain, or a private app file on
   Android and Linux (Android Keystore: https://github.com/danbri/factoidal-core/issues/1504).

## What does bind a port

- The pod at `http://192.168.1.50:8770/` used on 2026-12-07 was `factoidal lws-serve`, started by
  hand on the Mac for a test. It is not part of the app.
- The only listener in the phone host is the WebDriver endpoint behind
  `-BubblePopDangerously...` launch arguments (loopback mode, or one private network address with
  one client; never 0.0.0.0). It has no relation to bookmarks.

Tracking: https://github.com/danbri/factoidal-core/issues/1500 (bookmarks in a remote LWS pod).
