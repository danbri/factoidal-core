# Find and a queued tab switch

The visible X11 package showed both wrap directions, the offscreen match
and Escape clearing the marks. It also showed no marks in the second tab
after two queued keys. In that replay the preceding tab had a chance to
present the requested result, so it establishes the visible outcome but
does not force an outstanding reveal at the tab transition.
[Window replay](https://github.com/danbri/factoidal-builds/actions/runs/46671355800/artifacts/15501452361)

The installed test now supplies that exact state at the production
`documentChanged` seam, with an outstanding reveal in one document and
a new document with no matches. It checks the selected tab's scroll and
scene bytes. The Lean theorem `FindState.documentChanged_clears_reveal`
states that a document change clears the old count and position and
cannot request a reveal. The Rust addition is an installed test only.
[Acceptance](https://github.com/danbri/factoidal-core/issues/1296)
