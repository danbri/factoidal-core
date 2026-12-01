# Native press and tab decisions from Foafnaut 0.38.0

## `native_press.ts`

| 0.38 function | Current owner or remaining decision |
| --- | --- |
| `pointerRequest` | Lean `WebDocument.NativeLinkFrames.issue`, `.find`, and `.hit` use the presented frame token and retain its geometry. Native `Browser::shown` records scroll for that frame and `Browser::reset_page_view` clears the token on a document commit. Before a token, the current link handler drops the pointer input. |
| `beginPress`, `movePress` | The native host still carries the initial and latest coordinates. Lean `WebDocument.inputOp` uses `WebSelection.isClick`, `granularity`, and `Selection.ofClicks` for the action. The release carries its own endpoint. |
| `pointerNode` | Lean script pointer events still accept a selected node. The 0.38 rule to remember the down node and use it as a fallback only for up or cancel has no full equivalent in native input. Native link presses retain their down hit, ordinary releases require the same presented hit and scripted primary releases pass the down node to Lean's live activation. |
| `pressPointers` | Native calls synchronously serialize input and the Lean `WebSession.serve` API orders jobs within a task. The 0.38 asynchronous busy-move skip and the rule that a failed hit must not suppress a queued release have no native pointer reducer. |
| `beforeFirstFrame` | Ported to `WebGesture.beforeFirstFrame` and exposed through `gesture` with action `beforeFirstFrame`. The host supplies its untouched `batch` and previous `waiting`, with each entry's nested `event.kind`, and gets `ready` and new `waiting`. |

The first-frame reducer drains oldest input before the new batch. The proof
also confines bypasses to resize, close and occlusion once a press is queued.
Guards replay the old stamped press, move, release, command and cancel order.
They check lifecycle bypass, an empty drain batch and preservation of the
original stamp at the renderer operation. Desktop startup and tab handling
still need to call this operation for it to affect input latency.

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
