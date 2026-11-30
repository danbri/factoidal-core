# BubbleWrap wheel batching

The first native scroll package builds from `6ca9803739738a1ad96ee65bc22319cb8d620160`. This follow-up keeps its Lean scroll reducer and reduces the number of frame requests when multiple trackpad samples are already queued.

AppKit puts a kind-12 phase or horizontal event between vertical samples. The current BubbleWrap browser has no action for that event. Its frame loop used to stop after each kind-11 sample, so an already queued burst of 120 same-direction samples could request 120 frames. The focused Rust fixture feeds that burst and a subsequent pointer event, and the new loop requests one wheel frame before processing the pointer event. Unqueued samples follow the ordinary pump schedule. A stationary page does no wheel reduction.

The native queues and the Rust frame loop join deltas only where the signed sum fits and the deltas have the same direction. Reversals and discrete events keep their queue order. Lean's `wheelScroll_same_direction` proves that two same-direction deltas against the same layout have the same final clamped position as their sum, including the ends of the page. A future consumer of kind 12 would need to revisit the Rust loop's handling of that event.

The shared C coordinate fixture covers sign and overflow boundaries. The Rust fixture covers the interleaved burst, deferred pointer event, reversal and overflow. AppKit's production bridge also passed an injected native queue replay with a 20-byte event record. The counts above describe synthetic requests. Wall-clock timing and physical trackpad behaviour remain to be measured.
