# Native input before the first presentation

This continues [the native UI migration](https://github.com/danbri/factoidal-core/issues/1233),
especially acceptance items 23 and 43. The historical behaviour is
`native_press.ts`'s `beforeFirstFrame` as called by `run_html.ts`.

## Statements before implementation

Recover the saved Lean reducer from
`71a402b7ac054e6d8dd9849b97d53102686ee3ef` without replacing other current
gesture work. For any event type and supplied event-kind function:

- Once a frame has been presented, the ready events are exactly the old
  waiting events followed by the incoming batch, and no event remains held.
- If input is already waiting and no frame has been presented, only resize,
  close and occlusion events can be ready. These events must remain able to
  unblock or close the window.
- The ready and waiting lists together have exactly the number of events
  supplied by the prior waiting list and incoming batch. The reducer neither
  fabricates nor multiplies entries; it preserves original event payloads.

These are ordering, admission and resource invariants of the reducer.
They do not establish a wall-clock latency bound or prove that the platform
delivers every OS event. The Rust adapter must retain timestamps and flags,
drain waiting events even when the first successful presentation is followed
by an empty OS batch, and preserve unconsumed events across a render break.
The existing native OS queue limit and its refusal behaviour also need to be
preserved across the extra waiting queue, without adding a host policy clamp.

## Source defect and integration

The native `show_document` startup loop previously took every initial event
but retains only resize. Its main event loop also processes a press after a
failed/no-drawable presentation, before the browser has a presented hit frame.
The migration restores the Deno rule: keep all events, hold a first press and
the ordered input behind it until a presentation, and let window lifecycle
events pass through. This is window-first-presentation behaviour, matching
the old Deno `firstFrameAt`; per-document asynchronous ownership is a separate
obligation.

The recovered reducer now lives in `labs/demos/foafnaut/WebGesture.lean` and
is exposed as `gesture/beforeFirstFrame`. It preserves incoming order and
payloads, including cancellation after a press. Its bounded wrapper retains
the oldest 65,536 waiting events, the ceiling already used by
`native_window.m`'s OS queue. Lean returns an explicit refused count and a
Console diagnostic for excess input. Lifecycle bypass still applies when
the waiting queue is full. This is an explicit overflow policy: a late
release or cancellation can be refused when capacity is exhausted.

The desktop loop retains its startup batch, uses the reducer before a first
successful presentation or while input is held, and drains the admitted
queue before consuming another OS batch. A successful presentation releases
held input even when the next OS batch is empty. A failed presentation with
no new input leaves the already bounded waiting list untouched; Rust avoids
serialising that unchanged list on each drawable retry. Once the window
has presented and no input is waiting, the admitted batch is an identity
and requires no engine call.

## Rust boundary

| Changed file under `labs/demos/foafnaut` | Operation and Lean decision |
| --- | --- |
| `native-core/src/input.rs` | Carries the existing native event ABI, timestamps and flags through the JSON call; stores and replays the lists returned by `WebGesture.boundedFirstFrame`. The two no-call cases are reducer identities. It adds no input classification or capacity policy. |
| `native-core/src/lib.rs` | Exports the shared input adapter for native hosts. |
| `native-desktop/src/window.rs` | Re-exports the shared, unchanged 20-byte native event layout used by OS window calls. |
| `native-desktop/src/main.rs` | Reads OS events, retains batches across render breaks, reports Lean diagnostics through the existing Console, and records whether GPU presentation succeeded. It invokes the shared adapter and processes Lean's returned order. |

The adapter has no window or GPU dependency and can be used by the iPhone
and iPad hosts. This slice wires it into the desktop loop; it does not claim
that UIKit already calls it. Existing Rust input decisions elsewhere in
`main.rs` are not migrated by this change. Full pointer UX and timing remain
acceptance items 43 and 23.

## Checks on 5 December 2026

The pinned Lean 4.33.1 toolchain checked the final `WebGesture.lean` source
with no warnings and exit status zero. From the explicit `formal/lean4`
working directory, after the JSON import build used for the Console slice:

```sh
PATH=/home/agent/.elan/bin:$PATH LEAN_NUM_THREADS=2 LEAN_STACK_SIZE_KB=16384 \
  lake env lean /workspace/scratch/8ef2949b0563/factoidal-core/labs/demos/foafnaut/WebGesture.lean
```

The shell had a 4 GiB virtual-memory limit. All 26 module guards passed,
including the restored initial-down/move/up/cancel order, resize/close/
occlusion bypass, empty-batch release, bounded refusal and public JSON
operation fixtures. The five new public theorems reported:

| Theorem | Axioms |
| --- | --- |
| `WebGesture.beforeFirstFrame_presented` | none |
| `WebGesture.beforeFirstFrame_waiting_allows_only_lifecycle` | `propext`, `Quot.sound` |
| `WebGesture.beforeFirstFrame_count` | `propext`, `Quot.sound` |
| `WebGesture.boundedFirstFrame_waiting_le` | `propext` |
| `WebGesture.boundedFirstFrame_count` | `propext`, `Quot.sound` |

From `labs/demos/foafnaut/native-core`, the final adapter check was:

```sh
PATH=/home/agent/.cargo/bin:$PATH cargo test --locked --offline input::tests
```

All three tests passed: steady-state identity without an engine call;
unchanged event fields, lifecycle delivery, no-drawable/empty-batch retries
and successful empty-batch release; and unmodified refusal/diagnostic
transport. These Rust tests supply engine replies and check the adapter;
the Lean guards and theorems check the policy. They do not substitute for
testing the compiled shared-library operation.

These checks establish source-level admission and conservation properties
and the shared transport's tested behaviour. They do not establish bounded
wall-clock latency, platform delivery of every event, startup responsiveness
while synchronous document loading runs, per-document ownership across
navigation, or visible behaviour in a packaged macOS/iPhone/iPad browser.
The source and runtime compiler, JSON conversion and platform presentation
receipt remain outside these proofs. Acceptance items 23 and 43 remain open.
