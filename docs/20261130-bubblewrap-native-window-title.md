# Active page title in the native window

Both existing window bridges expose `ng_set_title`. AppKit applies the UTF-8 value to the NSWindow title and SDL applies it to the native Linux window. BubbleWrap now retains that binding and passes the title already supplied by Lean for the first document, a committed navigation, and the tab left active by selection or close. A pending load or a completed download leaves the current title in place.

The same Lean title already appears in the tab strip, so this adds no engine call and no per-frame work. Empty titles use the window's existing Foafnaut label. A string with an embedded NUL also uses that label so the C bridge receives a well-formed argument. Rust tests cover the UTF-8 and fallback representations and the existing packaged tab test checks title extraction and independent active-tab state.
