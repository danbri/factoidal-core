# FOAF graph input queue policy

The `graphInput` function in Foafnaut 0.38.0's `run_html.ts` replaced its last
waiting event when it belonged to the same page and was the same kind of
resize, pointer move or clock tick. Resize and pointer move kept the new
coordinates. A clock tick added its elapsed time to the pending tick.
Presses, releases, keys and text stayed in order.

`WebGraph.QueuedInput.replaceTail` carries those decisions into Lean.
The renderer exposes them through `graphQueuedInput`. The request supplies an
optional `pending` event and a `next` event, each with integer `page`, `kind`,
`a` and `b` fields. The page value identifies a document instance. The reply
has a `replacement` event when the queue tail can be replaced and `null` when
the caller should append the new event. The caller must only pass a pending
tail that has yet to start.

The Lean theorems prove that events from different pages and discrete events
cannot be replaced, and that paired clock ticks preserve elapsed time.
Executable guards cover latest resize and move coordinates, ordered mouse
press and release, key and text events, and the response format. Existing
`graphStart`, `graphEvent` and `graphModel` in the renderer already own graph
initialisation, model transitions, layout and drawing.

Desktop graph routing, the renderer command pump and its native bindings
remain pending for [#1303](https://github.com/danbri/factoidal-core/issues/1303).
