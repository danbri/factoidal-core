# When the phone apps sync with the pod (2026-12-09)

Owner, 2026-12-09, verbatim: "When does phone app sync pod?" This record gives the answer from the
code of `main` on that day. Tracking: https://github.com/danbri/factoidal-core/issues/1500.

The rule is in Lean: `PodCopy.due` in `labs/demos/foafnaut/WebState.lean` (op `podDue` in
`WebPod.lean`). The host (`BrowserView::pod_tick` in `tools/ios/view-host/src/browser_host.rs`,
called from `bpk_view_poll_pod` on each display tick) asks Lean what is due and runs the request on
its own thread. iOS and Android use the same code.

| Job | When |
|---|---|
| `load` (read the bookmarks and history containers) | at app start (first poll with a pod set); then again 15 minutes (`podReloadAfter`, 900,000 ms) after the last good load |
| `flush` (send queued changes) | a bookmark or feed-list change: at once; history: after 10 visits (`podHistoryBatch`) or 5 minutes (`podHistoryWait`) after the first queued visit, whichever comes first |
| after a failure | wait 30 s, doubled for each failure in a row, at most 10 minutes (`podBackoff`) |

Consequences:
- A change made by another device or program (for example bookmarks written to the pod by a
  script) shows in the app at the next start, or up to 15 minutes after the last load.
- The poll runs only while the display link runs. Since the idle fix
  (https://github.com/danbri/factoidal-core/issues/1553, 9e295a8cd) the link pauses at rest, so a
  due reload waits for the next touch or other wake. Not measured on a phone yet.
- There is no "sync now" control and no push from the pod (LWS notifications,
  https://github.com/danbri/factoidal/issues/890, are not used by the app).
