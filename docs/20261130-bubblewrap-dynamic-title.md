# Live title updates in BubbleWrap

A BubblePopJS turn keeps its live DOM in Lean. Native hosts can request
`tabTitleHint` at script-session start to receive the same bounded title
already used by document inspection. On a changed turn Lean reads the
current DOM and sends `tabTitle` when it has a new value. An empty string
clears the title and restores the native window's existing Foafnaut label.
Absent title fields preserve the current value. The previous wire shape
continues to apply to other callers.

BubbleWrap passes the receipt to the owning tab and updates the OS title
for the active tab. A title produced during startup is available before
the first frame and when a navigation commits. Later keyboard, pointer,
timer and resize turns share the same receipt handling. Inactive tabs
keep their own title, and switching tabs presents that title. Scheduling
of background scripts follows the existing host policy.

On the signed Apple Silicon b995 engine, `inspect` with the script
command array returned the correct new title and made no CSS layout.
Thirty warm samples per fixture put the additional call at 0.042 ms
for a 197-byte page, 6.365 ms for 57,140 bytes and 33.191 ms for
285,140 bytes. First calls took 0.156, 11.469 and 56.396 ms. The live
receipt removes the additional host call and command replay. The cost
of the new Lean read on changed turns awaits an exact candidate timing.
Static pages, unsubscribed clients and unchanged turns pay for no title
traversal.

The Lean properties cover disabled reporting, no DOM change and the
first receipt. The packaged test covers a startup title assignment,
timer mutation, duplicate suppression after an unrelated DOM mutation,
an empty title, and preservation of the other tab's title. It also checks
that an unsubscribed script caller receives no field. Run that test with
the matching renderer on hosted Linux and Apple Silicon. In each signed
window replay, navigate to a page with an initial and delayed title,
switch tabs, and verify both the tab labels and the OS window title.
