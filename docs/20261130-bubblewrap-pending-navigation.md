# BubbleWrap pending navigation

The address bar displays the destination returned by Lean as soon as it
accepts an address, link, or history action. It shows the scheme at the
start of a long pending address. The page stays in place while the request
is pending. A thin dashed toolbar rail indicates activity, and the existing
Reload control becomes Stop. A failed load keeps the attempted address
editable, with a failure label where it fits and a red toolbar rail.
Stopping restores the committed address. Text edited during a load stays
available after the load ends.

Each tab retains its own pending generation. Replacing or stopping a load
drops the Rust future. Only a matching generation can settle the Lean cue.
Committed history advances after page preparation succeeds. An inactive
tab's pending cue stays with that tab.

Lean's `PendingNavigation.settle_inactive` and
`PendingNavigation.settle_replaced` cover stale completions.
`height_navigation_feedback` proves that the feedback keeps the chrome
height. The packaged Rust test exercises the typed route with a missing
scheme, Stop, failure, a replaced load and successful commit.
