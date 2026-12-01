# Native press and tab decisions from Foafnaut 0.38.0

## `native_press.ts`

| 0.38 function | Current owner or remaining decision |
| --- | --- |
| `pointerRequest` | Lean `WebDocument.NativeLinkFrames.issue`, `.find`, and `.hit` use the presented frame token and retain its geometry. Native `Browser::shown` records scroll for that frame and `Browser::reset_page_view` clears the token on a document commit. Before a token, the current link handler drops the pointer input. |
| `beginPress`, `movePress` | The native host still carries the initial and latest coordinates. Lean `WebDocument.inputOp` uses `WebSelection.isClick`, `granularity`, and `Selection.ofClicks` for the action. The release carries its own endpoint. |
| `pointerNode` | Lean script pointer events still accept a selected node. The 0.38 rule to remember the down node and use it as a fallback only for up or cancel has no full equivalent in native input. Native link presses retain their down hit, ordinary releases require the same presented hit and scripted primary releases pass the down node to Lean's live activation. |
| `pressPointers` | Ported to `WebGesture.PointerQueue.submit` and `.settle`, exposed through `gesture` with action `pointerQueue`. Native calls still do not invoke this reducer. Lean `WebSession.serve` already orders jobs within a task. |
| `beforeFirstFrame` | Ported to `WebGesture.beforeFirstFrame` and exposed through `gesture` with action `beforeFirstFrame`. The host supplies its untouched `batch` and previous `waiting`, with each entry's nested `event.kind`, and gets `ready` and new `waiting`. |

The first-frame reducer drains oldest input before the new batch. The proof
also confines bypasses to resize, close and occlusion once a press is queued.
Guards replay the old stamped press, move, release, command and cancel order.
They check lifecycle bypass, an empty drain batch and preservation of the
original stamp at the renderer operation. Desktop startup and tab handling
still need to call this operation for it to affect input latency.

The pointer queue carries opaque numeric tickets. Submit a `down`, `move`,
`up` or `cancel` phase with its ticket. Lean answers `start`, `wait` or `skip`
and the resulting queue. The host reports `settled` once when the active hit
finishes or fails, as the old promise chain did in its finally handler. Lean
then returns the oldest waiting ticket to start. A host will need to keep
the OS event and the owning document or tab with each ticket and return them
unchanged when it runs that hit.

The proofs cover preservation of the queue when a busy move is dropped,
appending discrete input in arrival order, and starting the oldest event
after settlement. The tests put a release and a cancel behind a down hit,
suppress a busy move and check that both queued events still start in order
when the down hit settles. They also check the response format.

## `native_html_tabs.ts`

| 0.38 function or group | Current owner or remaining decision |
| --- | --- |
| `cap`, `live`, `slotFor`, `ownWorker`, `show` | `WebHistory.openTab`, `selectTab`, `closeTab` and `tabLimit` own browser tab choices. Native `Tab::new` and `Engine::session` use a renderer session for a tab. The old worker cap, spare priority, reuse and least-recently-shown sharing of an engine slot have no corresponding Lean pool reducer. |
| `prewarm`, spare handling in `slotFor` and `startSlot` | No Lean policy for taking a spare or replenishing it after two seconds. Task startup and timers are host operations. |
| `clientOf`, `watch`, `endSlot`, `close`, `terminate` | Lean `WebSession.serve`, `.close` and `.cancel` own task queue shutdown and refusal. Failed startup reassignment to the first available worker, whole-pool failure and keeping a last empty worker were separate TypeScript choices. Native tab/session ownership does not implement that shared pool topology. |
| `tabNow`, `withTab`, `route`, `current`, `globalSession`, `mapTurn` | Native tabs carry their own engine handles, so the old async-context precedence and global-to-local script and GPU page number remapping have no parallel reducer. Lean `WebSession.call` addresses a concrete handle and `.serve` answers in arrival order. The TypeScript lane preference and fallback, `prefetchLayers` routing and active-only `dropLow` are worker coordination choices. |
| `fontsFor`, `pageFonts`, serif and monospace replay, `broadcastLoad` | Lean `WebDocument.pageFonts` and the held-font and bundled-font logic decide what the renderer needs. The TypeScript 64-source recency set and replay across the Deno worker pool are separate choices, outside current native per-session font loading. |
| Other parts of `startSlot`, `stats`, `rssMB`, `round` | Legacy engine copies and fallback for engines without sessions belonged to the old Deno bootstrap. Timing, rounding and process memory counters were diagnostics. |

The existing Lean Veil `FramePipeline` model addresses worker assignment and
ordered events at the specification level. Its one-page-per-worker invariant
does not implement the TypeScript pool's worker-sharing or warm-spare policy.
