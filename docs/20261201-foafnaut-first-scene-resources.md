# Foafnaut first scene and late resources

The paired live checks found a longer whole-document preparation time for
Wikipedia and Slashdot in the combined BubbleWrap preview. The sites changed
between runs. The fixture below holds one response at a time while serving
identical document and resource bytes on loopback.

## What the two hosts do

In 0.38.1, the Deno window starts image transfers while reading linked sheets
six at a time, retaining document order. It asks Lean to discover successive
CSS imports and background images and starts font transfers once it has the
sheets. A page whose scripts run waits for its images before starting scripts.
A script-free window can draw fallback text in the first frame. The host
subsequently supplies its decoded images and redraws. Headless and
single-shot checks wait for the images. Later script turns can ask Lean to
inspect current commands for newly admitted styles and images. The driver
batches those requests and updates the session's layout fields. [0.38.1 resource loader](https://github.com/danbri/factoidal-core/blob/bd0d78dd12ff727140262b5f88934c69d1f2d005/labs/demos/foafnaut/native_html_document.ts#L547) · [0.38.1 frame delivery](https://github.com/danbri/factoidal-core/blob/bd0d78dd12ff727140262b5f88934c69d1f2d005/labs/demos/foafnaut/run_html.ts#L883)

The combined native preview waits for its entire `Document::load_external`
call. It reads styles and classic scripts in sequence, discovers nested
imports, then receives and decodes images in sequence before waiting for font
faces. On a cold URL, the window cannot request the target page's first frame
plan until this finishes. On a warm navigation, the current page can still be
shown with the loading control while the replacement future waits. Loading
feedback and the target page's first scene measure different events.
[Native document loading](https://github.com/danbri/factoidal-core/blob/0eb20528f4f6e335718e950aa1e6c88a14ed09b5/labs/demos/foafnaut/native-desktop/src/document.rs#L184) · [Native navigation](https://github.com/danbri/factoidal-core/blob/0eb20528f4f6e335718e950aa1e6c88a14ed09b5/labs/demos/foafnaut/native-desktop/src/main.rs#L2327)

## Controlled timing probe

Use the exact native Linux bundle and the same cached Ubuntu image as the
sealed HTTPS fixture. In a disposable container with `--network none` and
`NET_ADMIN`, assign the fixture address `93.184.216.34/32` to the loopback
interface. Copy in the probe and the checked bundle before running it.

```sh
ip link set lo up
ip addr add 93.184.216.34/32 dev lo
python3 probe-first-scene.py "$bundle" --headless
xvfb-run -a -s '-screen 0 800x600x24' python3 probe-first-scene.py "$bundle"
```

For the X11 command, set `SDL_VIDEODRIVER=x11` and select the existing Mesa
lavapipe ICD with `VK_DRIVER_FILES` as in the sealed acceptance replay.
The network namespace guard refuses a host with another interface. Each
case serves the same HTML, linked sheet, nested import and image. The server
holds the chosen response's headers and body for up to 1.2 seconds,
releasing them early if a first scene is observed. Baseline, delayed image, delayed linked sheet
and delayed import each get a fresh browser process. The receipt records
request order and the timestamp of the first scene signal relative to
release. The headless measurement requires a real scene payload. The
window measurement stops at the first `requesting frame plan` trace on
a cold explicit URL and does not require Vulkan presentation to return.
It establishes scene handoff for this cold startup path. The trace is
unlabelled, so a host with a preliminary frame would need a URL-labelled
handoff receipt to measure this fixture.

The combined archive's headless probe returned identical scene counts in
all four cases, at 4,228 floats, one linked stylesheet and one image.
Each delayed case yielded its scene after the response gate opened. The
control took 2,667 ms, the delayed image 4,671 ms, the delayed linked
sheet 3,727 ms and the delayed import 4,479 ms in this AMD64 container
under Apple Silicon emulation. These elapsed times describe the local
probe. The causal comparison uses the response gate and scene ordering.

The separate cold-window run also requested its first scene only after
release for all three delayed resources. The control reached the frame
plan at 4,139 ms, with the delayed image at 4,954 ms, the linked sheet at
4,794 ms and the import at 6,124 ms. Every case requested the HTML, linked
sheet, import and image in that order. A synthetic fixture that reports its
scene while the image is still held verifies that the probe distinguishes
the opposite outcome.

## First implementation slice

Keep linked styles and their admitted imports before the first scene.
Have Lean's existing inspection and script-plan answers produce an explicit
initial-resource phase plan. First defer only images on pages whose Lean
plan runs no scripts. Keep the existing full image and layout input for
script start and single-shot output. Lean selects the image keys and URLs,
transfer admission and fallback, and decides when an accepted effect needs
relayout. The host holds the transport futures, moves bytes, and invokes
the existing checked image upload and render request fields. A page with no
deferred requests has no pending job, callback or polling work.

Carry the owning document identity and navigation serial on late replies.
Dropping, replacing or closing a tab drops its pending work. Test that a
reply from the previous document cannot alter the new tab's pixels or
script-visible layout. Preserve resource caps and redirects and inspect
again only after a meaningful change to the supplied sheets or held DOM.
After that slice, use a separate change to restore bounded overlapping CSS
and image transfers, retaining the ordering of the stylesheet plan and
aggregate byte budget. The engine already holds a `Net.Subresource.Table`
and routes transfer answers by ID. The Rust `network::fetch` currently
borrows its session for an entire transfer. A bounded transport pump can
carry multiple IDs while serialising each engine call on the owning
session. CSS imports remain ordered where they affect the cascade.

The first visible regression should hold a script-free image until the
first target scene, then check the fallback and its replacement after
release. A linked sheet and an admitted import should continue to arrive
before that styled scene. Separate checks should cover a scripted page,
retiring a tab and a real compositor receipt with pixels. This timing
probe does not itself test visible fallback or the late repaint.

## Lean phase decision

`L4Factoidal.Rendering.InitialImagePhase.plan` returns a nonempty ordered
image effect only for a normal window with zero declared scripts and
without a startup session. It keeps the supplied resource order and
records the owning engine session and navigation generation. Headless
and single-shot output, pages with scripts, form-only sessions and
empty lists produce no deferred effect. The six theorems were checked
individually and each reports only `propext`.

## Resumable native transport

The native buffered transfer driver now issues each Lean wire effect
separately. Waiting for bytes borrows only the HTTP codec library. Starting,
resuming or cancelling a transfer borrows its owning session for one Lean
call. The caller supplies the same navigation generation at each step.
Replies also carry the originating session, generation, transfer ID and
wire step. The driver checks those fields before submitting a reply to Lean
or returning its bytes. The owning session retains Lean's resource provenance,
and each network answer uses the current per-engine cookie jar.

The existing eager callers drive the same operation and socket worker in
the same order. The driver makes the same start, answer and cancel calls.
No resource work is scheduled for another phase by this change. The existing
cold-window and headless timing receipts still document the eager baseline.
No timings for the new window scheduling are available yet.

The focused Rust probe uses the signed 0.39.0 macOS renderer and a local
socket with a held image body. It confirms that the owning session can still
inspect a document while the body is held, that only the owning session and
generation can receive the reply, and that a queued effect can be cancelled
before its socket starts. The owner and generation checks are exercised in
Rust. The six Lean theorems above cover the phase decision and its document
identity independently.

## Window scheduling

After linked and imported CSS, the window loader supplies the inspected
image order and its navigation generation to the existing Lean startup
plan. Lean adds the deferred effect for an eligible page and the host uses
that same startup decision when it starts the document. Script and form
sessions and headless loads retain eager images. Image-free windows send
no extra Lean call or network work. Bundled and admitted web fonts stay
ahead of the first scene.

Only a successful presentation of the owning page arms the image batch.
The window drives one image transfer at a time through a separate socket
worker, leaving the stylesheet, document and favicon workers available.
The batch keeps the remaining byte and time budgets from document
preparation, excluding time spent waiting for the first presentation.
A selected tab can resume after the current transfer. Closing a tab or
committing a replacement drops its pending effects and old Lean session.
The owning session and navigation generation govern both the transfer
and installation. A successful Lean image upload marks the active
document for redraw through the usual layout path.

The signed 0.39.0 renderer test seeds the effect from an inspected external
image key and deterministic image bytes. It confirms the fallback scene,
rejects a different session or generation, then checks that the owner
has a different Lean scene with one held image. This verifies the scene
transition. The separate exact-renderer test exercises the startup wire
decision for a normal window, script and form startup, a headless request
and a page without images.

For an exact matching Linux package, run the sealed loopback probe on a
working compositor as described above, adding `--expect-progressive`.
It checks the URL-labelled presented fallback and a later presented frame
with the image. Held CSS and its import must still be released before the
first frame. For the held image case, the first frame must arrive before
response release. Run `--headless` separately to retain the complete scene
comparison. The older recorded baseline measures scene handoff rather
than confirmed presentation. An exact candidate window receipt and
compositor pixel captures of both frames are still due. macOS also needs
that physical check with the candidate app and bundled renderer. In either
window, hold an image during tab close or replacement navigation and verify
that no late repaint reaches the replacement tab.

## Combined preview staging

The follow-on combines the progressive image branch with the external
program confirmation above the corrected `c61bec1d` preview. The native
address branch qualifies the JSON boolean explicitly so it elaborates in
the full document input handler. The document guards exercise routing an
external address and opening its exact target only with activation from
the matching committed confirmation.

The pinned Lean kernel checked the combined `WebDocument` and document
guards against the matching dependency objects. The document entry points
report only `propext`, `Classical.choice` and `Quot.sound`. Clippy and all
33 ordinary Rust tests passed. The signed 0.39.0 renderer verified the
held transfer's session and generation and the subsequent image scene
transition. Synthetic frame reports passed the four timing probe cases,
and the probe rejected the eager-image control. Candidate window timing,
pixels and the matching engine's packaged confirmation replay remain due.
