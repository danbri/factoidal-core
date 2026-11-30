# Foafnaut desktop host policy audit

Source review of the Deno and Rust desktop launch paths at `2001a7e1b7`.
Font decisions are tracked separately. The findings describe source
paths and existing Lean contracts. No browser run or new proof was made
during this review.

## First for cutover

- **Top-level requests and redirect hops.** Deno's ordinary page loader
  uses runtime automatic redirects or implements the redirect statuses,
  redirect URL rules, POST-to-GET rewrite and final status handling in
  TypeScript. Its Tor branch and the Rust host already step Lean's
  navigation operation and execute the returned wires. Reuse that
  operation for the normal Deno path after carrying the cookie jar through
  the Lean navigation steps. `Net.Navigation` currently omits credentials,
  while Deno uses Lean's existing cookie rules for each hop. Preserve
  `Set-Cookie` on a redirect, the original initiator, and the POST body on a
  307/308 when writing parity checks. Rust still needs a POST transport
  capability for this flow.
  [Deno redirects and status](../labs/demos/foafnaut/native_html_document.ts#L98)
  [Deno cookie integration](../labs/demos/foafnaut/run_html.ts#L687)
  [Lean navigation](../formal/lean4/L4Factoidal/Net/Navigation.lean#L23)
  [Lean navigation cookie selection](../formal/lean4/L4Factoidal/Net/Cookies.lean#L836)
  [Rust wire capability](../labs/demos/foafnaut/native-desktop/src/network.rs#L47)

- **Script and stylesheet transfers.** Deno's direct classic-script path
  uses the general document reader. Its Tor branch and Rust use the Lean
  subresource operation, where the script destination can apply
  MIME, `nosniff`, mixed-content and per-hop checks. Deno's XSLT reads also
  use the document reader, and the older-engine fallback for subresources
  uses a host origin rule and fetch. Use the engine's subresource operation
  for direct scripts and give XSLT and local-file reads explicit engine
  decisions. Gate the legacy fallback on supported engine capability and
  preserve its compatibility only where needed.
  [Direct classic script](../labs/demos/foafnaut/native_html_document.ts#L530)
  [XSLT fetch](../labs/demos/foafnaut/native_html_document.ts#L499)
  [Local and older-engine fallback](../labs/demos/foafnaut/native_html_document.ts#L251)
  [Lean subresource policy and theorems](../formal/lean4/L4Factoidal/Net/Subresource.lean#L94)

- **Link activation and new tabs.** Rust can choose a link destination
  before dispatching the page pointer event. Deno dispatches the pointer
  and independently follows the hit link. By inspection, neither host
  gates this independent link follow on script cancellation. Deno also
  gates a form's `_blank` on a regex over host event cause strings.
  Have Lean return the navigation effect after the page event and default
  action, using its trusted activation state for a new tab. Exercise a
  cancelled anchor, a normal anchor, and trusted and timer-driven
  `_blank` submissions in each host. The programmable page already has
  Lean event dispatch and user activation. Unscripted pages can keep a
  direct Lean hit and gesture path without starting a script session.
  [Rust destination before dispatch](../labs/demos/foafnaut/native-desktop/src/main.rs#L631)
  [Rust link gesture and route](../labs/demos/foafnaut/native-desktop/src/navigation.rs#L106)
  [Deno pointer and route](../labs/demos/foafnaut/run_html.ts#L2294)
  [Deno form admission](../labs/demos/foafnaut/run_html.ts#L890)
  [Lean activation and dispatch](../labs/demos/foafnaut/WebScripts.lean#L1546)

## Next for parity

- **Resource load plan and admission.** Rust combines styles and classic
  scripts, takes a fixed number in that order and uses a shared remaining
  byte budget before starting images. It treats a failed script as a
  failed navigation, treats a failed stylesheet as a diagnostic and
  unconditionally requests liberal handling for a remote document.
  Deno has separate resource limits and strict/liberal branches. Lean
  inspection already names scripts, HTML and background images, styles
  and missing imports, and Lean defines the admission modes. Expose a
  resource plan and a decision for failed resources and the effective page
  mode. Keep streaming limits, parallel scheduling and cancellation in the
  hosts, feeding explicit limit and failure results to Lean. Verify that
  pages with no resources require no additional call.
  [Rust resource and mode handling](../labs/demos/foafnaut/native-desktop/src/document.rs#L140)
  [Deno resource and mode handling](../labs/demos/foafnaut/native_html_document.ts#L515)
  [Lean inspection](../labs/demos/foafnaut/WebDocument.lean#L822)
  [Lean admission](../labs/demos/foafnaut/WebAccept.lean#L120)

- **Resource encoding and script start.** Rust uses lossy UTF-8 for linked
  sheets and classic scripts. Deno likewise decodes CSS and Tor classic
  scripts as UTF-8, and the direct reader without a decoder falls back to
  UTF-8. Feed bytes and response metadata to a Lean, resource-kind-specific
  decoder. Reuse the existing Encoding implementation and the classic
  script rule used by Lean's XHR path. A separate part of the same seam
  should say whether a script session is needed. Rust adds counts for
  classic scripts, modules and event handlers, and Deno combines these
  descriptors independently. Lean inspection already calculates all three.
  Deno also falls back to a TypeScript QuickJS plan on any `scriptPlan`
  error. Keep an explicit legacy adapter if needed for old binaries and
  distinguish an absent operation from a failed engine call.
  [Rust decoding](../labs/demos/foafnaut/native-desktop/src/document.rs#L157)
  [Rust script count](../labs/demos/foafnaut/native-desktop/src/document.rs#L265)
  [Deno script and stylesheet decoding](../labs/demos/foafnaut/native_html_document.ts#L530)
  [Deno legacy script plan](../labs/demos/foafnaut/run_html.ts#L527)
  [Lean classic script decoding](../formal/lean4/L4Factoidal/Net/Xhr.lean#L778)

- **User-visible navigation outcomes.** Deno writes a refusal document in
  the host and pushes the refused URL into history. Rust logs a failed
  navigation and keeps the displayed page. Rust also treats any returned
  script error as a failed turn, while Deno logs page script errors and
  continues. Define shared outcomes for commit, download, refusal and
  cancellation in the engine, using existing route, history, download
  and script operations. Give engine/session failures and page script
  exceptions distinct return values. The host can execute the file write
  or show the engine's diagnostic page.
  [Deno refusal document](../labs/demos/foafnaut/native_html_document.ts#L423)
  [Deno failed navigation](../labs/demos/foafnaut/run_html.ts#L1774)
  [Rust navigation outcome](../labs/demos/foafnaut/native-desktop/src/main.rs#L743)
  [Rust script turn check](../labs/demos/foafnaut/native-desktop/src/main.rs#L84)
  [Lean history and route operations](../labs/demos/foafnaut/WebDocument.lean#L1156)

- **Tab and document identity.** Deno selects the active tab on close and
  retains up to 25 closed tabs. New Tab reuses a prepared page object across
  tabs. The source documents that typed form values can appear in another
  tab until submission. Move open, close, activate and reopen transitions
  into Lean, with separate document identities for equal URLs. The host
  can cache immutable preparation and allocate workers for Lean's identities.
  Exercise simultaneous New Tabs with distinct form state and closing a
  non-active tab.
  [New Tab and close policy](../labs/demos/foafnaut/run_html.ts#L1042)
  [Engine worker allocation](../labs/demos/foafnaut/native_html_tabs.ts#L152)

- **Fallback routing.** The Deno desktop uses the Hub's shared router,
  which has a second route classifier for engines without `shellRoute`.
  Make the matched engine's route operation the decision boundary on
  desktop. Keep the route adapter responsible for executing system and
  window effects from the enum. Removing the fallback also requires
  checking the Hub's deployed Wasm versions.
  [Deno route adapter](../labs/demos/foafnaut/run_html.ts#L1517)
  [Compatibility router](../docs/web/hub/foafnaut/link-route.mjs#L169)

## Follow-up

Both hosts already ask Lean for route classification, address-field
editing, chrome hit tests, command decoding and history transitions.
They still decide some address-field focus and press/release behaviour
and which route outcomes to handle. A shared chrome input action can
return the next shell state and clipboard, navigation or repaint effects.
Raw input normalisation, window system effects, GPU presentation, DNS,
TLS, OS capability checks and transport time/byte bounds belong in host
adapters. Those are distinct from decisions about what document action
to take when a host reports a result.
[Rust shell input](../labs/demos/foafnaut/native-desktop/src/navigation.rs#L179)
[Lean shell input operations](../labs/demos/foafnaut/WebDocument.lean#L1219)
