# BubblePopKitView embedding API

BubblePopKit already exposes a low-level C ABI. Foafnaut opens a renderer
session, supplies document and input data, and receives render plans and
effects. BubbleWrap runs the desktop event loop and carries those effects
to the platform. `BubblePopKitView` would be the app-facing interface for
embedding one of those views inside an existing native window. Foafnaut can
use the same interface for each tab. The 0.40.0 package ships the engine
ABI and Foafnaut desktop application. A public embeddable view is proposed.
[Renderer adapter](../../labs/demos/foafnaut/native-desktop/src/engine.rs) ·
[Window adapter](../../labs/demos/foafnaut/native-desktop/src/window.rs) ·
[Lean host contract](../../formal/lean4/L4Factoidal/HostContract/Model.lean)

## Interoperability targets

WKWebView and Android WebView both provide app-owned views for loading
web content, observing navigation, controlling history and requesting
native UI. WKWebView exposes configuration and navigation and UI delegates.
Android distributes those responsibilities across settings, `WebViewClient`
and `WebChromeClient`. Their semantics and platform capabilities differ.
[Apple WKWebView](https://developer.apple.com/documentation/webkit/wkwebview) ·
[Android WebView](https://developer.android.com/reference/android/webkit/WebView)

The WebView Community Group distinguishes full embeddable views from
browser-like views that give the embedding app less access to page content.
Its scenario report discusses file and network access, injected scripts,
messaging, permissions and privacy. Can I WebView tracks compatibility
across implementations, and the group publishes test apps and guidance.
These are suitable targets for behavioural comparisons. The group’s public
work does not specify one shared native embedding API.
[Usage scenarios](https://webview-cg.github.io/usage-and-challenges/) ·
[Compatibility project](https://caniwebview.com/) ·
[Reference test apps](https://www.w3.org/groups/cg/webview/tools/)

Servo is a concrete precedent for the lower-level interface. It exposes a
view handle, a delegate, a rendering context and explicit repaint, and its
project has begun designing a C wrapper interface.
[Servo WebView](https://doc.servo.org/servo/struct.WebView.html) ·
[Servo C API work](https://servo.org/blog/2026/07/31/june-in-servo/)

## First interface

Give each view an opaque handle and an explicit lifetime. The configuration
selects an ephemeral or app-owned persistent data store. Two views can
deliberately share a store through a supplied handle. A new view receives its
own ephemeral store by default.

- Load a URL request or HTML with an explicit base. A local file load takes
  a read grant. Provide Stop, Reload, Back and Forward.
- Emit typed events for navigation start, redirect, commit, finish,
  cancellation and failure. Identify each event by its navigation handle.
  Report current URL, title, available history directions and loading state.
- Attach to an existing platform view, resize at the device scale, relay
  focus and input, and request presentation when a frame is ready.
- Offer typed decisions for external navigation, new views, permissions and
  downloads. An embedder can restrict an effect within the permissions Lean
  has granted. Keep file access and host capabilities explicit.

Put the lifecycle and policy contract in Lean and adapt the existing
renderer and host effects. A versioned C ABI with opaque handles and defined
ownership is suitable for language bindings. The first binding can be an
AppKit `NSView` with a Swift interface. Android can use an Android `View`
over the same contract once its presentation, input and accessibility paths
are available. Rust work, if required, is confined to the platform and I/O
boundary and recorded as such. LWS and HTTP/2 stay in Lean.

Script evaluation, script injection and native messaging can follow with
explicit capabilities. Separate script worlds, origin and frame checks,
and revocation with the document generation must have executable tests
before exposing a messaging bridge to embedded pages.

## First acceptance

Embed two independently resizable instances in an ordinary Mac app. Use the
same local fixtures with WKWebView, Android WebView and BubblePopKitView
where available, recording capability differences. Exercise an HTML load,
an HTTPS redirect, Stop and failure, history and keyboard focus. Verify one
terminal result per navigation and that a late reply cannot commit into a
closed view. Exercise independent stores and an explicitly shared store.
Run the equivalent navigation trace through Foafnaut to check that the
embeddable view reuses the browser’s lifecycle and policy. Run WPT separately
to measure web content behaviour. Record platform bindings, test gaps and
any Rust file changes alongside the implementation.
