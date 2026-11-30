# BubbleWrap wheel timing

The signed Apple Silicon preview scrolled the W3C home page on a physical trackpad. In use, the page movement lagged and there was no visible scroll-position indicator. The native host combines consecutive wheel events, asks Lean to clamp the next position to the content, builds and serialises a scene, then presents it. The 0.38.1 Deno host could reuse a page layer for movement inside its current band.

The native window's existing measurement mode now emits a wheel sample on the first successful presentation for each coalesced update. The origin is the first queued wheel event's bridge timestamp. The endpoint is the event clock after presentation returns. The record includes its frame number, the position returned by Lean and two wall-time components. `prepareMs` covers the work from entering the frame to having a scene ready for the GPU host. `presentMs` covers the remaining work until presentation returns. This does not measure display scan-out.

The existing wheel coalescing tests and a Cargo check passed on Apple Silicon. A locked, paired window replay is still required to compare the latency distributions and to measure a change to layer reuse.

A separate Lean change adds an outline and thumb at the right edge when scrolling. The thumb reports the position in the view and carries no new hit region. An untouched view at the top leaves the content-height measurement lazy. Lean proves the thumb's end stays inside the view. Focused guards cover the top, midpoint, bottom and an out-of-range input. The installed window appearance still needs a matching engine and display replay.
