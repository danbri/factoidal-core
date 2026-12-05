# Native iOS touch cancellation

5 December 2026. Branch: `wip/bubblewrap-native-ui-reconciliation`.

The existing UIKit view now sends the engine's cancellation action when iOS
cancels a touch. Previously, `touchesCancelled:withEvent:` called
`touchesEnded:withEvent:`, which sent a normal pointer release. That release
could click the pressed control and run its default action, including form
submission. An OS interruption must not become a successful tap.

## Adapter and engine boundary

[`BubblePopView.m`](../tools/ios/BubblePopView.m) records a weak identity for the
touch that owns the current press. Move, end and cancel callbacks act only if
their touch set contains that owner. End and cancel clear the identity before
dispatching into the engine. A normal end retains the existing release wire;
cancel sends only `pointerCancel`, without the sender's usual initial
`pointerMove`.

The whole gesture uses the existing trusted WebDriver `actions` route with
input source `touch1` and pointer type `touch`. The adapter does not switch to
the direct script-pointer route or use Release Actions, which intentionally
synthesizes releases. It adds no Rust or Objective-C click policy.

The existing Lean implementation supplies the semantics:

- [`WebDriver.Actions.actionOf`](../formal/lean4/L4Factoidal/WebDriver/Actions.lean)
  parses `pointerCancel`. `Actions.step` clears that source's pressed buttons
  and emits cancellation at its stored coordinates.
- [`PageEvents.lowPointer`](../formal/lean4/L4Factoidal/WasmVM/Hosts/PageEvents.lean)
  dispatches `pointercancel`, releases capture, dispatches `touchcancel`,
  sends the existing boundary events and clears pressed/pending/over state.

No Lean changes are needed for this adapter repair.

## Touch lifetime and view lifecycle

Apple's [UITouch documentation](https://developer.apple.com/documentation/uikit/uitouch)
describes the same touch object across a gesture and permits a reference for
that sequence. Its [UIEvent documentation](https://developer.apple.com/documentation/uikit/uievent)
advises copying event information instead of retaining event-owned objects.
The view therefore uses `__weak UITouch *` for identity and takes a local
reference only while handling a callback. It does not add ownership from the
view to a touch that refers back to the view.

Apple's [cancellation documentation](https://developer.apple.com/documentation/uikit/uiresponder/touchescancelled(_:with:))
identifies application inactivity and removal of a view from its window as
cancellation triggers. Those cases use the existing cancellation callback;
the patch adds no second synthetic event in `didMoveToWindow` and runs no
page code from `dealloc`. The latter already destroys the owned engine
session.

The current view creates its document and host once in `initWithDocument`.
Its `documentURL` is configuration before the view enters a window; there is
no in-place reload or replacement-session API in this view. A future API
must terminate the old input sequence before replacing that session. This
repair does not add such an API or change the existing browser loader.

## Behavioral engine evidence

[`test_touch_cancel.py`](../tools/ios/test_touch_cancel.py) replays the phone's
request format through the actual engine C ABI. It creates four fresh
sessions: display scales 1 and 3, each with and without explicit pointer
capture. All **20 checks passed** against the engine built from commit
`7291cd24b970f022dec3e950b5b8239c19a40079`, whose library SHA-256 is
`b1ef2966098a40211861c2de9790f3f724338c81c1500dfb6af57c661adf8e14`.

In every case, the initial press reaches the form button. Cancellation emits
one `pointercancel` and one `touchcancel`, releases capture when present, and
emits no move, release, click or form navigation. A later raw `pointerUp` is
inert. A fresh tap still dispatches the release and click and submits the
form. That last control demonstrates the release-to-activation mechanism
that made forwarding cancellation to the old end handler incorrect.

The run took approximately 0.95 seconds. It exercised input dispatch and
form navigation results without GPU drawing or real network navigation.
The test source SHA-256 was
`0dfdcb601b16e8ea6dbbcf4865f6de51dc3f0c8056c456dbd8615950e28c5116`.
It can be repeated with an explicitly selected engine:

```sh
python3 tools/ios/test_touch_cancel.py --lib /path/to/libweb-render.so
```

## Compiler and device acceptance

The existing macOS CI job in
[`check-foafnaut-native-desktop.yml`](../.github/workflows/check-foafnaut-native-desktop.yml)
now syntax-checks `Probe.m` and `BubblePopView.m` against both Apple SDKs:

| SDK | Target |
| --- | --- |
| `iphoneos` | `arm64-apple-ios18.0` |
| `iphonesimulator` | `arm64-apple-ios18.0-simulator` |

Each invocation obtains its SDK sysroot with `xcrun` and uses
`-fobjc-arc -Wall -Wextra -Werror -fsyntax-only -DBUBBLEPOP_VIEW_PROBE`.
These targets match `build-probe.sh`. The path triggers include iOS `.m`
and `.h` files. The existing push filter remains `wip/1233-native-desktop`,
so this branch needs a pull-request event or `workflow_dispatch` to run the
job.

YAML parsing and shell syntax validation passed locally. The Apple SDK
compiler step has **not run in this Linux workspace**. It checks Objective-C
compilation only; it does not link, sign, install or launch an app.

The first [Apple SDK CI run](https://github.com/danbri/factoidal-core/actions/runs/47558139930)
on `7e68e95d007e2657ca1a0a3064f66d52a03eb80b` found an existing unused
`NSNotification *note` parameter in the memory-warning observer. The new
warning gate correctly failed before the iOS Rust checks could run. This
follow-up explicitly discards that unused parameter with `(void)note`; it
keeps `-Werror` and the observer's behaviour.

The corrected [platform CI run](https://github.com/danbri/factoidal-core/actions/runs/47560768595)
on `30cb8c247e5806a57e1acdc912aa7950f6399cfc` passed. Its
[Apple mobile job](https://github.com/danbri/factoidal-core/actions/runs/47560768595/job/145801261585)
executed the UIKit syntax checks against both device and Simulator SDKs and
then passed both Rust host/shared-renderer target checks. Ubuntu/macOS Rust
jobs and Android shared-core/renderer target checks also passed. These are
compiler and ordinary-test receipts, with no app link, installation or
UIKit callback execution.

The engine regression likewise does not execute UIKit callbacks. Touch
identity, weak-reference lifetime and callback ownership remain
source-reviewed until platform execution. Remaining device acceptance is a
pressed control interrupted by app inactivity or view removal on iPhone and
iPad, followed by a normal tap. No installed-browser interaction or frame-rate
result is claimed by this worknote.
