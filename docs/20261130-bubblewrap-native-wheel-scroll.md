# Vertical scrolling in BubbleWrap

Both native window bridges report signed vertical content motion in backing
pixels. BubbleWrap carries event kind 11 into the next browser frame request.
Lean applies that motion, clamps the offset to the current layout and draws
the page and its link regions with the same offset. Scroll positions belong
to tabs and reset when a document commits. A pending frame does not replace
the displayed hit regions.

The layout height is retained as a deferred calculation. A stationary
document at its starting position does not scan the boxes for scroll bounds.
When it scrolls, the calculation runs once per kept layout.

The focused Lean checks cover the sign convention, top and bottom clamping,
one-pixel motion and the bounds of a short page. The matching native renderer
fixture checks that the frame changes, the link region moves by the reported
offset and picking uses the moved region. The fixture also checks that
scrolling back to the top restores the original frame. Release verification
still needs that fixture against the matching renderer and a physical
two-finger gesture on Apple Silicon.

[Native desktop tracker](https://github.com/danbri/factoidal-core/issues/1233)
