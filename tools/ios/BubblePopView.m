#import "BubblePopView.h"
#import "BubblePopTouch.h"
#import "BubblePopTrace.h"
#import "BubblePopMemory.h"
#import "BubblePopThreads.h"
#import "BubblePopDisplay.h"
#import "BubblePopFrameTime.h"
#import "BubblePopStartup.h"
#import "BubblePopTextIndex.h"
#import <QuartzCore/CAMetalLayer.h>
#import <QuartzCore/QuartzCore.h>
#import <Metal/Metal.h>
#import <AVFoundation/AVFoundation.h>
#import <Security/Security.h>
#import <math.h>
#import <stdio.h>
#import <stdlib.h>
#import <sys/resource.h>
#import <sys/sysctl.h>
#import <sys/time.h>
#import <mach/mach.h>
#import <ifaddrs.h>
#import <arpa/inet.h>
#import <net/if.h>
#import <os/proc.h>

typedef struct ViewHost ViewHost;
extern ViewHost *bpk_view_create(void);
extern void bpk_view_destroy(ViewHost *);
extern void bpk_view_presented(ViewHost *);
// Additive lifecycle notification, on the same main runloop as render/query.
extern void bpk_view_invalidate_surface(ViewHost *);
extern uint64_t bpk_view_elapsed(const ViewHost *);
extern int32_t bpk_view_render(ViewHost *, void *, const char *, const char *, uint32_t, uint32_t,
                               double, uint8_t *);
extern char *bpk_view_query(ViewHost *, const char *, const char *, uint32_t, uint32_t);
// Startup, resize and touch answers are Rust strings. Presentation and query answers belong to Lean.
extern int32_t bpk_view_set_bundled_name(ViewHost *, const char *);
extern char *bpk_view_document_start(ViewHost *, const char *, const char *, uint32_t, uint32_t,
                                     uint32_t, uint32_t, uint8_t);
extern uint8_t bpk_view_needs_runtime_resize(ViewHost *, uint32_t, uint32_t, uint32_t);
extern char *bpk_view_resize_start(ViewHost *, const char *, uint32_t, uint32_t, uint32_t, uint8_t);
extern char *bpk_view_touch(ViewHost *, const char *, const char *, uint32_t, uint32_t, uint32_t, uint8_t);
extern void bpk_view_runtime_free(void *);
extern char *bpk_view_script_presentation(ViewHost *, uint64_t, uint8_t, uint32_t, uint32_t, uint32_t);
// Script network of a network page (fetch, XMLHttpRequest; issue 1473; view-host/src/script_network.rs):
// the `net` turn with the replies that came, or NULL; writes 1 to the last argument while a request
// waits or runs. Release the answer with bpk_view_runtime_free.
extern char *bpk_view_script_network(ViewHost *, uint64_t, uint32_t, uint32_t, uint32_t, uint8_t *);
// The engine-drawn browser chrome (issue 1473, step 1; view-host/src/lib.rs). bpk_view_input takes
// a touch (kinds 2, 3, 4, 14; UIKit points), a typed code point (kind 9) or a key down (kind 16, USB
// HID usage, modifiers in flags) and answers the kBrowser* bits. bpk_view_document answers the
// committed document {"url","source"} once; release it with bpk_view_runtime_free.
extern int32_t bpk_view_set_browser(ViewHost *, uint32_t);
extern uint32_t bpk_view_input(ViewHost *, uint32_t kind, double x, double y, int32_t key, uint32_t flags);
extern char *bpk_view_document(ViewHost *);
// A network page loads on a navigation thread (bit kBrowserLoading of bpk_view_input). The display
// link polls it; the answer has the kBrowser* bits (4: take the document; 64: still loading).
extern uint32_t bpk_view_poll_navigation(ViewHost *);
// The pod sync of bookmarks and history (issue 1500) and the feeds of the new tab page: Lean says
// when a sync or a fetch is due; each runs on its own thread. Answers kBrowserRedraw when a sync
// ended, kBrowserNavigated when the new tab page was made again with new feed items.
extern uint32_t bpk_view_poll_pod(ViewHost *);
// The source of TLS trust anchors for network pages (issue 1473, step 2; owner, 2026-12-06:
// "2A with B also implemented"): "platform" (Apple SecTrust, the default) or "webpki" (the
// Mozilla roots in the app). Answers 1, 0 after the first TLS load (no change), -1 unknown name.
extern int32_t bpk_view_set_tls_roots(const char *);
extern int32_t bpk_view_set_build_commit(const char *);
// The system text size (issue 1568): the raw value of the Dynamic Type category. The engine decides
// the text size from it (WebSelection.osTextPercent); view-host/src/text_facts.rs only keeps it.
extern void bpk_set_os_text_category(const char *);
// The pinch (issue 1568): the scale limits in thousandths that the engine gave for the page
// (WebSelection.pinchScaleLimits), and the last pinch end that the view host has taken:
// (sequence << 1) | 1 when the text size changed (a new frame follows). Both may be read on any thread.
extern void bpk_pinch_limits(uint32_t *minScale, uint32_t *maxScale);
extern uint64_t bpk_pinch_done(void);
// Long press, tabs (issue 1473; owner, 2026-12-07: "Lean, so it is portable. We can do more native
// later."). bpk_view_context_menu opens the engine's touch menu for the link under the press and
// answers {"href","handled"}; Lean draws the menu over the page and takes the taps on it through
// bpk_view_input. A row that needs the platform (copy, share) sets kBrowserHostAction; then
// bpk_view_host_action answers {"copy":TEXT} or {"share":URL} once. The tabs control opens the
// engine's list of tabs, a touch menu of the same kind, through bpk_view_input. Lean decides every
// item.
extern char *bpk_view_context_menu(ViewHost *, double x, double y);
extern char *bpk_view_host_action(ViewHost *);
// Paste (issue 1473): the host action {"paste":MODE} asks for the pasteboard; the view reads
// UIPasteboard then, never before (iOS shows a paste notice at each read), and gives the text
// (NULL: none) with the same MODE. Answers the bpk_view_input bits.
extern uint32_t bpk_view_paste(ViewHost *, const char *mode, const char *text);
extern uint8_t bpk_view_address_focused(const ViewHost *);
// Pan and pinch on the page in browser mode (issue 1473): content movement in UIKit points (the
// next frame sends wheelMotion), and the end of a pinch (the engine chooses the text zoom).
extern uint32_t bpk_view_scroll_by(ViewHost *, double dy, uint32_t zoomUnit);
// The phases of a scroll gesture for the rubber band (1 finger, 2 fling, 3 end), and 1 while the
// page is pulled past an edge (the engine decides the pull and its return: WebHistory.rubberBand).
extern uint32_t bpk_view_scroll_phase(ViewHost *, uint32_t phase);
extern uint8_t bpk_view_pulled(const ViewHost *);
// The fling after a pan (WebHistory.flingStart, flingStep: the engine decides the motion, its end
// and the bounce at an edge). Start: the recognizer's speed in points per ms and the last tick's
// target time (1: a fling runs). Step: the tick's targetTimestamp (bits kFlingMoved, kFlingRunning).
// Stop: a touch on the page (1: a fling was running).
extern uint32_t bpk_view_fling_start(ViewHost *, double velocity, double now);
extern uint32_t bpk_view_fling_step(ViewHost *, double target, uint32_t zoomUnit);
extern uint32_t bpk_view_fling_stop(ViewHost *);
static const uint32_t kFlingMoved = 1;
static const uint32_t kFlingRunning = 2;
extern int32_t bpk_view_pinch(ViewHost *, double factor, double focusY, uint32_t width, uint32_t height,
    uint32_t zoomUnit);
// Scroll conventions of UIScrollView (boring mode, owner 2026-12-07; sources in section 3a of
// docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md):
// - The fling is decided in Lean (WebHistory.flingStep): the speed falls to 0.998 of itself each
//   ms (UIScrollView.DecelerationRate.normal), it ends below 0.02 points per ms, and past an edge
//   the rest of it goes into the rubber band. The view gives only the facts: the speed at release
//   is the pan recognizer's velocityInView: (Apple, UIPanGestureRecognizer), and each step is
//   asked for the display link's targetTimestamp, the time at which the frame is shown (Apple,
//   CADisplayLink.targetTimestamp), so the motion does not depend on the tick rate.
// - A touch during a fling stops it and goes no further (UIScrollView: a touch on a decelerating
//   scroll view stops the scroll and is not a tap on the content).
// - While a pan or fling runs the display link asks for 120 Hz (Apple, "Optimizing ProMotion
//   refresh rates for iPhone 13 Pro and iPad Pro": CAFrameRateRange with preferred 120 for
//   tracking content; Info.plist CADisableMinimumFrameDurationOnPhone).
static const float kScrollMinimumHz = 80;
static const float kScrollPreferredHz = 120;
// The address field for UITextInput (issue 1473): its edit state as JSON {"address","cursor",
// "anchor","focused",...} (indexes in Unicode scalar values; release with bpk_view_runtime_free),
// and the selection set by index or, with text not NULL, that range replaced (answers kBrowser* bits).
extern char *bpk_view_address_field(const ViewHost *);
extern uint32_t bpk_view_address_select(ViewHost *, uint32_t anchor, uint32_t cursor, const char *text);
// The bundled font directory (view-host/src/lib.rs): the app's `fonts` resource folder, the pinned
// OFL set of third_party/fonts. The engine chooses fonts from it before frames (bundledFonts).
// Answers 1 when set, 0 when the path is not a directory, -1 for a null or non-UTF-8 path.
extern int32_t bpk_view_set_font_dir(ViewHost *, const char *);
extern int32_t bpk_view_set_offline_page(ViewHost *, const char *);
// The bookmarks pod's access token (Settings, issue 1473): read from the Keychain at start; the
// engine's Settings form gives a new one as the host action {"podToken":TOKEN}. Never logged.
extern int32_t bpk_view_set_pod_token(const char *);
extern int32_t bpk_view_set_profile_dir(ViewHost *, const char *);
static const uint32_t kBrowserConsumed = 1;
static const uint32_t kBrowserAddressFocused = 2;
static const uint32_t kBrowserNavigated = 4;
static const uint32_t kBrowserRedraw = 8;
static const uint32_t kBrowserLoading = 64;
static const uint32_t kBrowserHostAction = 256;
// UIKit's default press time for a long press (UILongPressGestureRecognizer).
static const NSTimeInterval kLongPressSeconds = 0.5;
static const uint32_t kBrowserText = 9;
static const uint32_t kBrowserKey = 16;
// USB HID keyboard usages (UIKeyboardHIDUsage) that the view sends as key facts.
static const int32_t kHIDReturn = 0x28;
static const int32_t kHIDBackspace = 0x2A;
static const int32_t kHIDEscape = 0x29;
static const int32_t kHIDRightArrow = 0x4F;
static const int32_t kHIDLeftArrow = 0x50;
// The horizontal move of the space-bar cursor (floating cursor) for one Left or Right key, in
// points. An approximation: the engine does not give the caret geometry to UIKit yet.
static const CGFloat kFloatingCursorStepPoints = 9.0;
// The time split of the last bpk_view_render call (view-host/src/lib.rs): engine, decode, plan,
// upload, acquire, encode, submit, present (ms), dataBytes, tileBytes, gpuPass (ms, or -1), then
// the seven counts of the GPU pass timer. Returns the count written.
extern uint32_t bpk_view_timing(const ViewHost *, double *, uint32_t);
// Test only (view-host/src/lib.rs): set a shader change by name (1 known, 0 not known), and read
// its result on the last shader made (1 applied, 0 not applied, -1 none yet) with its note.
extern int32_t bpk_view_set_shader_test(ViewHost *, const char *);
extern int32_t bpk_view_shader_test(const ViewHost *, char *, uint32_t);
// Test only: replay the last successful plain buffers or composite ops/held textures.
// No new scene/raster upload (1 presented, 0 no drawable, -1 error).
extern int32_t bpk_view_redraw(ViewHost *);
// desired_maximum_frame_latency of the surface (view-host/src/lib.rs): set 1, 2 or 3 (1 set, 0
// another value: no change), and read the value that the next frame uses. The view host's default
// is 2.
extern int32_t bpk_view_set_frame_latency(ViewHost *, uint32_t);
extern void bpk_view_set_trace(ViewHost *, uint32_t on);
extern int32_t bpk_view_set_start_page(ViewHost *, const char *name);
extern uint32_t bpk_view_frame_latency(const ViewHost *);
// nextZoomUnit of the last render reply (view-host/src/lib.rs): the zoom unit the engine gives for
// the next frame when the request had animationZoomUnit; 0 when the reply had none.
extern uint32_t bpk_view_next_zoom_unit(const ViewHost *);
// frameClass of the last render reply as JSON text, copied when it fits (view-host/src/lib.rs);
// answers its length, 0 when the reply had none.
extern size_t bpk_view_frame_class(const ViewHost *, uint8_t *, size_t);
// Compositor layers (view-host/src/lib.rs; contract section 9 of
// docs/designissues/2026-12-03-gpu-compositor-layers.md). set_layers: 1 on, 0 off (answers 1; a
// refused composite frame is drawn from a plain render call, layers stay on). layer_stats: counts since start,
// in this order: compositeFrames, compositeSameFrames, fallbackFrames, rastersMade, rasterPx,
// textureBytes (held now), compositeOps (sum), compositeOpsMax, gpuRasterMs, gpuCompositeMs (-1 for
// none), compositeErrors. layer_fallback_reasons: the reason counts as a JSON object text.
// bpk_view_render answers 2 for a compositeSame reply: no submit, the shown image stays.
extern int32_t bpk_view_set_layers(ViewHost *, uint32_t);
extern int32_t bpk_view_set_texture_pool(ViewHost *, uint32_t);
extern uint32_t bpk_view_layer_stats(const ViewHost *, double *, uint32_t);
extern size_t bpk_view_layer_fallback_reasons(const ViewHost *, uint8_t *, size_t);
// The device state of layerLimits (record 8.6 of the layers record): os_proc_available_memory(), a
// memory warning since the last call (1/0), lowPowerModeEnabled (1/0), thermalState (0 to 3).
extern void bpk_view_set_device_state(ViewHost *, uint64_t, uint32_t, uint32_t, uint32_t);
// {"policy","plainRedraws","forgotAll"} as JSON text, copied when it fits; answers its length.
extern size_t bpk_view_layer_policy(const ViewHost *, uint8_t *, size_t);
// The WebDriver endpoint (view-host/src/lib.rs; https://github.com/danbri/factoidal-core/issues/1386).
// start: the engine's gate, then the listener; writes {"ok":true,"mode","address","port","secret"}
// or {"ok":false,"error"} and answers its length. client NULL: loopback mode. poll: answers the
// waiting requests (at most 8), -1 with no endpoint. stats: {"mode","port","served","refused",
// "navigations"}.
extern size_t bpk_view_webdriver_start(ViewHost *, uint64_t session, const char *address, uint32_t port,
    const char *client, uint8_t *out, size_t capacity);
extern int32_t bpk_view_webdriver_poll(ViewHost *, uint32_t width, uint32_t height);
extern size_t bpk_view_webdriver_stats(const ViewHost *, uint8_t *, size_t);
extern void bpk_view_webdriver_stop(ViewHost *);
extern void web_render_free(void *);
// The asynchronous host (issue 1505; view-host/src/async_view.rs): the loop of frame_loop.rs, the
// loop of the Android host, runs on one render thread with a 64 MiB stack; this view posts ticks
// and inputs and never waits for the engine. After bpk_async_create the view makes no other
// bpk_view_* call on _host until bpk_async_destroy has returned.
typedef struct AsyncView AsyncView;
extern AsyncView *bpk_async_create(ViewHost *, void *surface, const char *html, const char *url,
    const char *bundledName, uint32_t browser, uint32_t permitAudio, uint32_t layers);
extern void bpk_async_destroy(AsyncView *);
extern uint32_t bpk_async_tick(const AsyncView *, double now, double target, double widthUnits,
    double heightUnits, double screenScale);
extern uint32_t bpk_async_touch(const AsyncView *, uint32_t kind, double x, double y, double timestamp,
    uint32_t taps);
extern uint32_t bpk_async_pan(const AsyncView *, uint32_t state, double dy, double velocity, double now);
extern uint32_t bpk_async_key(const AsyncView *, uint32_t kind, int32_t key, uint32_t flags);
extern uint32_t bpk_async_long_press(const AsyncView *, double x, double y);
extern uint32_t bpk_async_pinch(const AsyncView *, double factor, double focusY);
extern uint32_t bpk_async_device(const AsyncView *, uint64_t memory, uint32_t warning, uint32_t lowPower,
    uint32_t thermal, const char *thermalName, double displayHz);
extern uint32_t bpk_async_invalidate(const AsyncView *);
extern uint32_t bpk_async_address_select(const AsyncView *, uint32_t anchor, uint32_t cursor, const char *text);
extern uint32_t bpk_async_paste(const AsyncView *, const char *mode, const char *text);
extern char *bpk_async_address_field(const AsyncView *);
extern char *bpk_async_host_action(const AsyncView *);
static const uint32_t kAsyncTickAgain = 1;
static const uint32_t kAsyncPresented = 2;
static const uint32_t kAsyncKeyboard = 8;
static const uint32_t kAsyncHostAction = 16;
static const uint32_t kAsyncFieldChanged = 32;
// Launch argument: 1 the asynchronous host, 0 the main-thread loop of this file; no value: on in
// browser mode (the app's default), off with -BubblePopBrowser 0 (issue 1505).
static NSString *const kAsyncLoopKey = @"BubblePopAsyncLoop";
// Lean runtime (src/runtime/thread.cpp): the stack size of each new Lean thread. The default on
// 64-bit systems is 1 GB, which iOS refuses ("failed to create thread" when the page's
// AudioContext starts its dedicated render task). The lean program reads LEAN_STACK_SIZE_KB for
// this; a library must call the function itself.
extern void *lean_internal_set_thread_stack_size(size_t);

// BubblePopJS steps that the engine counts as 1 ms of page clock in a script turn (the start
// request's "instructionsPerMs"; the engine default is LeanJS.stepsPerMs, 500). At 500, the turn of
// the ident page that builds its score (5.3 M steps) moves the page clock 10 s, so the picture
// jumps. Measured on Linux x86-64 with the same engine: 7,972 to 8,007 steps per ms on an idle
// machine. The touch lines below give the rate of each turn on the phone.
static const uint32_t kBubblePopStepsPerMs = 7000;

// A presentation turn that takes longer than this gets one line on standard error.
static const double kSlowTurnMs = 100.0;

// Display rate of the frame loop (CADisplayLink preferredFrameRateRange, in Hz). The owner's target
// is 60 to 90 Hz, and heat and battery matter, so the preferred rate is 60 by default. The launch
// argument -BubblePopDisplayHz 60, 80, 90 or 120 sets the preferred rate for animation (any other
// value is refused and 60 is used; BubblePopDisplay.h). Console line at start:
// {"bubblepopDisplayHz":{"requested":r,"used":N}} (requested 0: no argument; "refused":true when the
// value is not allowed). A rate above 60 on a ProMotion iPhone also needs
// CADisableMinimumFrameDurationOnPhone in Info.plist.
static const float kDisplayMinimumHz = 30;
static const float kDisplayMaximumHz = 120;
static NSString *const kDisplayHzKey = @"BubblePopDisplayHz";

// The animation time of a frame (BubblePopFrameTime.h): the launch argument -BubblePopFrameTime
// target (default: the display link's targetTimestamp, rounded to whole ms) or callback (the time
// when the callback runs, truncated: the rule up to build 13, for comparison runs). Another value
// is refused and target is used. Console line at start:
// {"bubblepopFrameTime":{"requested":"..","used":"target|callback"}} ("refused":true for a refused
// value). One origin, taken once at the first presented frame (_frameOrigin, CACurrentMediaTime):
// the frame time, the script turn time and the GPU loop start are all elapsed ms from it. Script
// turns keep the callback rule in both modes (the sound run stamps its reports with the script
// clock); the frame time is at most one tick after it.
static NSString *const kFrameTimeKey = @"BubblePopFrameTime";

// The start line {"bubblepopStart":{...}} (BubblePopStartup.h): marks on the CACurrentMediaTime
// clock, set once each. Probe.m sets main and pageRead.
double BubblePopStartupMarks[kStartupMarks];

void BubblePopStartupMark(int which) {
    if (which >= 0 && which < kStartupMarks && !(BubblePopStartupMarks[which] > 0))
        BubblePopStartupMarks[which] = CACurrentMediaTime();
}

/// The process start on the CACurrentMediaTime clock, from the kernel (sysctl KERN_PROC_PID,
/// p_starttime, wall clock) and one pair of readings; 0 when the kernel does not give it.
static double processStartMedia(void) {
    int mib[4] = {CTL_KERN, KERN_PROC, KERN_PROC_PID, getpid()};
    struct kinfo_proc info;
    size_t size = sizeof info;
    memset(&info, 0, sizeof info);
    if (sysctl(mib, 4, &info, &size, NULL, 0) != 0 || size == 0) return 0;
    struct timeval start = info.kp_proc.p_starttime, now;
    gettimeofday(&now, NULL);
    double media = CACurrentMediaTime();
    return BubblePopStartupProcessMedia(start.tv_sec + start.tv_usec / 1e6, now.tv_sec + now.tv_usec / 1e6,
        media);
}

// bpk_view_timing gives kSplitStages stage times in milliseconds, then two byte counts, then the
// GPU time of the render pass, then four counts of the GPU pass timer, then the three reasons of
// its rejects, then the begin-minus-end time of the last end-before-begin reject (ms). kSplitValues
// is the size of the buffer; it is larger than the 19 values of today.
enum { kSplitStages = 8, kSplitValues = 20 };
enum { kSplitGpuPass = kSplitStages + 2, kSplitGpuCounts = kSplitStages + 3, kGpuCounts = 4 };
enum { kSplitGpuRejects = kSplitGpuCounts + kGpuCounts, kGpuRejectKinds = 3 };
enum { kSplitGpuOrderMs = kSplitGpuRejects + kGpuRejectKinds };

// Test option: the launch argument -BubblePopRenderScale 1, 2 or 3 (read through NSUserDefaults)
// sets the scale of the drawable in place of the screen's own scale. The page keeps its CSS size
// and gets a smaller device pixel ratio, so the GPU has fewer pixels to draw. It is for an A/B test
// of the GPU limit; a speed number from a scaled run is not a number of the release build.
static NSString *const kRenderScaleKey = @"BubblePopRenderScale";

// Test option: the launch argument -BubblePopShaderTest NAME (flat, tile-only, arrays-only, depth8,
// one-sample) changes the engine's scene shader (gpu::ShaderTest in native-desktop/src/gpu.rs) to
// split the GPU time of a frame. The picture is not correct, and a frame rate from such a run is
// never a frame rate of the product. Console line on each new result:
// {"bubblepopShaderTest":"NAME","applied":true|false,"reason":"..."}.
static NSString *const kShaderTestKey = @"BubblePopShaderTest";

// Test option: the launch argument -BubblePopGpuLoop SECONDS (read through NSUserDefaults; a value
// above 0 turns it on). The view runs as normal until SECONDS after the first presented frame, then
// stops script turns and engine render calls, and on every display tick draws the last scene again
// from the GPU buffers that the view host holds (bpk_view_redraw) and presents it. The record then
// gives the GPU pass time by itself: the redraw rate is set by the larger of the GPU pass time and
// the display interval. In the loop the display link asks for kDisplayMaximumHz, so that a rate
// above 60 Hz can show. Console line at the switch: {"bubblepopGpuLoop":"start","afterSeconds":N}.
// A frame rate from the loop is never a frame rate of the product.
static NSString *const kGpuLoopKey = @"BubblePopGpuLoop";

// The launch argument -BubblePopFrameLatency 1, 2 or 3 (read through NSUserDefaults) sets
// desired_maximum_frame_latency of the surface (gpu::Gpu::set_frame_latency); with no argument or
// another value the view host's default (2) stays. With 1 the surface has two drawables: the engine
// call and the wait for the drawable run in sequence on the main thread, and on the iPhone each frame
// took two display intervals (25.8 frames per second at scale 3 and at scale 2, 2026-12-03). With 2:
// 35.8 frames per second at scale 3, 49.8 at scale 2. Cost of 2: one more frame can wait in the
// queue, so the picture is up to one display interval later after an input. Console line at the
// first frame: {"bubblepopFrameLatency":{"requested":N,"used":N}} (requested 0: no argument).
static NSString *const kFrameLatencyKey = @"BubblePopFrameLatency";

// The scale rule while an animation runs. The launch argument -BubblePopAnimationScale 0, 1, 2 or 3
// (read through NSUserDefaults; default kDefaultAnimationScale, or kDefaultAnimationScaleWithLayers
// (0) with layers; 0 turns the rule off). While the rule
// is on and no fixed scale (kRenderScaleKey) is set, each render request has screenZoomUnit (the
// screen's nativeScale * 100) and animationZoomUnit (this value * 100), and the reply's nextZoomUnit
// (decided in Lean: Zoom.nextZoomUnit in formal/lean4/L4Factoidal/Rendering/Animation/Engine.lean)
// gives the scale of the next frame: at most this value while an animation runs or starts within
// 1,000 ms, the screen's own scale when nothing moves. Reason (iPhone, ident page, 2026-12-03): the
// GPU pass took about 33 ms at scale 3 and at most 16.7 ms at scale 2. Console line at the first
// frame: {"bubblepopAnimationScale":{"requested":r,"used":u}} (u 0: the rule is off; with
// "ignored":true when the argument has another value).
static NSString *const kAnimationScaleKey = @"BubblePopAnimationScale";
static const NSInteger kDefaultAnimationScale = 2;

// The launch argument -BubblePopFrameStats 1: each render request has "stats": true, and the
// one-second record has frameClass, the counts of the reply's frameClass over the period (a reply
// whose frameClass is a name counts 1 for that name; one whose frameClass is an object of numbers
// adds each number). Off by default: the engine does more work to count.
static NSString *const kFrameStatsKey = @"BubblePopFrameStats";

// Compositor layers, stage 1: on by default (owner, 2026-12-03: "Seems like layers or some
// successor should be default except when memory or gpu constrained"). The launch argument
// -BubblePopLayers 0 selects the plain path; 1 or no argument: layers. With layers every op request
// gets compositeLayers 1, compositeHave, compositeShaders and layerLimits (the view host adds them,
// with the device state of each frame), and the one-second record gets the layer fields
// (addLayersTo:). The engine decides the policy (compositePolicy: full, reduced, or a plain
// fallback when memory or the GPU is constrained). A refused composite frame is drawn from a plain
// render call; layers stay on. Console line at start:
// {"bubblepopLayers":{"requested":r,"used":u,"path":"layers"|"plain","why":...}}.
static NSString *const kLayersKey = @"BubblePopLayers";
// The launch argument -BubblePopTlsRoots platform|webpki: the TLS trust anchors of network pages
// (view-host/src/tls_roots.rs). No argument: platform. Console line at start:
// {"bubblepopTlsRoots":{"requested":...,"used":...}}. A Settings switch is an open item of
// https://github.com/danbri/factoidal-core/issues/1473.
static NSString *const kTlsRootsKey = @"BubblePopTlsRoots";
// The scale rule default with layers: 0 (off), so frames are drawn at the screen's own scale (full
// resolution, 3 on the iPhone). Phone runs of build 8: layers at full resolution serve as many
// frames as the plain path at scale 2. Without layers the default stays kDefaultAnimationScale.
static const NSInteger kDefaultAnimationScaleWithLayers = 0;

// The launch argument -BubblePopTaps "X,Y@MS;X1,Y1>X2,Y2@MS+DUR": scripted taps and drags, sent
// as the touches of touchesBegan/Moved/Ended are sent, MS after document startup. Read from
// the launch arguments only (NSArgumentDomain), never from stored
// defaults, so an old run cannot leave taps behind. Grammar, limits and event times: tools/ios/
// touch_script.py and its tests (test_touch_script.py); parseTouchScript is the same parser.
static NSString *const kTapsKey = @"BubblePopTaps";

// The launch argument -BubblePopDangerouslyEnableWebDriverOverNetwork CLIENT (test app only):
// a WebDriver endpoint on the phone's Wi-Fi address that lets in the one client address CLIENT
// (the Mac). Owner, 2026-12-03, verbatim: "2 dangerously webdriver, over wifi not need cable".
// The engine's Lean gate decides (Risk.webdriverEndpointNetwork: a private IPv4 bind address,
// one client, the secret, Host, no Origin, a lock after 16 refused requests). HTTP over Wi-Fi:
// the secret and the page's answers are clear text, so use it only on a network where each
// device is trusted. -BubblePopWebDriverPort N: the port (default kWebDriverDefaultPort). Both
// are read from the launch arguments only (NSArgumentDomain).
static NSString *const kWebDriverNetworkKey = @"BubblePopDangerouslyEnableWebDriverOverNetwork";
static NSString *const kWebDriverPortKey = @"BubblePopWebDriverPort";
enum { kWebDriverDefaultPort = 4444 };
static const char *const kReviewNotice = "EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE "
    "PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.";
enum { kTapMs = 80, kMoveMs = 16, kTapsMaxItems = 64 };
static const long long kTapsMaxCoord = 100000, kTapsMaxAtMs = 3600000, kTapsMaxDragMs = 60000;
// The launch argument -BubblePopTrace 1: one record for each frame on standard error, in the form
// that labs/demos/foafnaut/tools/trace_to_perfetto.py reads ({"type":"native-html-frame",...},
// BubblePopFrameTraceRecord in BubblePopTrace.h), and one for each presentation turn
// ({"type":"native-html-script","leanMs":...}). Off by default: a line for each frame costs time.
// -BubblePopSnapshotAt "MS,MS,...": pictures of the window at the first frame at or after each
// view time MS (BubblePopSnapshotTimes), files Documents/window-MS.png, each with a console line
// that gives the view time, the wall time, the page clock of the frame and of the frame shown
// before it (the picture is of what is on the screen, which can be an earlier frame). Without it:
// one picture, Documents/window.png, after 3,000 ms of view time, as before. Both are read from the
// launch arguments only (NSArgumentDomain). Tracking: https://github.com/danbri/factoidal-core/issues/1386.
static NSString *const kTraceKey = @"BubblePopTrace";
static NSString *const kSnapshotAtKey = @"BubblePopSnapshotAt";

// The number of values of bpk_view_layer_stats, and their indexes.
enum { kLayerStats = 14, kLayerComposite = 0, kLayerSame = 1, kLayerFallback = 2, kLayerRasters = 3,
    kLayerRasterPx = 4, kLayerTextureBytes = 5, kLayerOps = 6, kLayerGpuRaster = 8,
    kLayerGpuComposite = 9, kLayerErrors = 10, kLayerTexturesCreated = 11, kLayerPoolReuses = 12,
    kLayerPoolBytes = 13 };

// The launch argument -BubblePopMemoryOwners 1: each record gets "memoryOwners", the resident
// memory of the process by owner (BubblePopMemoryOwners in BubblePopMemory.h: leanHeap, malloc,
// gpuMapped, coreAnimation, audio, stacks, imageData, other, mappedMb) and "unmappedMb", the part
// of footprintMb that no region holds (mostly GPU memory). Off by default: the walk reads every
// region of the task once for each record.
static NSString *const kMemoryOwnersKey = @"BubblePopMemoryOwners";

// The launch argument -BubblePopThreadCpu 1: each record gets "threadCpu", the CPU time of the
// period by thread group (BubblePopThreadCpu in BubblePopThreads.h: main, sound, gpu, unnamed,
// named, their sum, and the process CPU time of the same period as "process"), with the thread
// count, the walk time and the three named threads that used the most. Off by default: the walk
// asks the kernel about every thread once for each record.
static NSString *const kThreadCpuKey = @"BubblePopThreadCpu";

// The launch argument -BubblePopTexturePoolMiB N: the bound of the pool of released layer
// textures, 0 to 64 MiB (bpk_view_set_texture_pool). 0, the default, is no pool: every raster
// makes a new texture. Off by default for build 10 (coordinator's decision): the gain on the
// phone GPU is not measured and the pool holds memory. Records give texturesNew, poolReuses
// and poolMb, so that one run with the option and one without compare raster time and footprint.
static NSString *const kTexturePoolKey = @"BubblePopTexturePoolMiB";

// A place in the address field for UITextInput: a UTF-16 offset into the copy of the field.
@interface BubblePopTextPosition : UITextPosition
@property (nonatomic, readonly) NSUInteger offset;
+ (instancetype)at:(NSUInteger)offset;
@end

@implementation BubblePopTextPosition
+ (instancetype)at:(NSUInteger)offset {
    BubblePopTextPosition *p = [[self alloc] init];
    p->_offset = offset;
    return p;
}
@end

// A range in the address field for UITextInput: UTF-16 offsets lo <= hi.
@interface BubblePopTextRange : UITextRange
@property (nonatomic, readonly) NSUInteger lo;
@property (nonatomic, readonly) NSUInteger hi;
+ (instancetype)from:(NSUInteger)a to:(NSUInteger)b;
@end

@implementation BubblePopTextRange
+ (instancetype)from:(NSUInteger)a to:(NSUInteger)b {
    BubblePopTextRange *r = [[self alloc] init];
    r->_lo = MIN(a, b);
    r->_hi = MAX(a, b);
    return r;
}
- (UITextPosition *)start { return [BubblePopTextPosition at:_lo]; }
- (UITextPosition *)end { return [BubblePopTextPosition at:_hi]; }
- (BOOL)isEmpty { return _lo == _hi; }
@end

// The software keyboard types into the engine's address field (UITextInput, issue 1473): the
// space bar, the space-bar cursor and the trackpad mode need UITextInput, not UIKeyInput alone.
// The view keeps a copy of the field from the engine's answers; every change goes to the engine.
@interface BubblePopView () <UITextInput>
@end

@implementation BubblePopView {
    ViewHost *_host;
    // The asynchronous host (issue 1505): the render thread owns _host while this is set.
    AsyncView *_async;
    // 0 not decided yet, 1 asynchronous host, 2 the main-thread loop (asyncLoop).
    NSInteger _asyncMode;
    CFTimeInterval _asyncDeviceAt;
    NSString *_document;
    // The engine says the address field has the focus: the view is first responder and UIKit
    // shows the software keyboard.
    BOOL _addressFocused;
    // The copy of the address field (bpk_view_address_field) in UTF-16 offsets, for UITextInput.
    NSString *_fieldText;
    NSUInteger _fieldCursor;
    NSUInteger _fieldAnchor;
    // Marked text (an input method): the engine has it in the field already; this is its range.
    NSRange _marked;
    // YES while the text input system itself makes the change: inputDelegate is not told.
    BOOL _inputSystemEdit;
    UITextInputStringTokenizer *_tokenizer;
    CGPoint _floatingStart;
    NSInteger _floatingSteps;
    // The bar above the software keyboard (inputAccessoryView), made once.
    UIToolbar *_keyboardBar;
    // A paste that the person started with a system control (UIPasteControl in the keyboard bar,
    // the edit menu, the keyboard's paste key, Command-V; issue 1555): iOS gives the text with no
    // "Allow Paste" prompt. It is kept here, for a short time only, for the engine's paste host
    // action that the Command-V key fact makes the engine ask for. Lean still decides the edit.
    BOOL _pasteGranted;
    NSString *_grantedPaste;
    CFTimeInterval _grantedPasteAt;
    // The kind of the page's focused text control ("url", "password", ...; the view host's field
    // copy says "page":true), or nil when the keyboard is for the address field (issue 1473).
    NSString *_pageTextType;
    // The composition of an input method while a page control has the keyboard (issue 1518):
    // kept here, typed into the control when it ends (unmarkText, or insertText: replaces it).
    NSString *_pageMarkedText;
    CADisplayLink *_displayLink;
    BOOL _started;
    NSNumber *_scriptSession;
    NSNumber *_scriptWake;
    uint64_t _scriptInitialClock;
    uint64_t _scriptStartViewTimeMs;
    uint64_t _scriptClock;
    NSArray *_animated;
    NSArray *_commands;
    NSString *_reportedRenderError;
    // Frame record (observability rule, 2026-11-05): one JSON line per second on
    // standard error, so a device run gives numbers, not an impression.
    double _statStart;
    double _statFrameMs[512];
    int _statCount;
    double _statPresentMs;
    double _statRenderMs;
    double _statCpuStartMs;
    int _statTicks;
    int _statRenders;
    int _statTurns;
    int _statSkipped;
    double _statSplitMs[kSplitStages];
    double _statDataBytes;
    double _statTileBytes;
    double _statGpuPassMs;
    double _statGpuCounts[kGpuCounts];
    double _statGpuRejects[kGpuRejectKinds];
    double _statGpuPassOrderMs;
    // The shader test option (kShaderTestKey) when its name is known, and the last result printed:
    // 1 applied, 0 not applied, -1 none yet.
    NSString *_shaderTest;
    int32_t _shaderTestState;
    // The scale of the drawable (renderScale) at the last drawFrame.
    CGFloat _lastScale;
    BOOL _reportedScale;
    double _statTickMs[512];
    int _statTickCount;
    CFTimeInterval _lastTickTimestamp;
    // Idle time: the frame loop has no display link. 0 while the loop runs.
    CFTimeInterval _idleStart;
    double _idleCpuStartMs;
    // Inputs of the last render call, for the rule "no work when nothing changes" (drawFrame).
    BOOL _needsRender;
    /// The display link time of the last pod poll (bpk_view_poll_pod), at most every 0.5 s.
    CFTimeInterval _podPolled;
    // A network navigation loads on its thread: the display link runs and polls it.
    BOOL _navigationLoading;
    // A script request of the page waits or runs (bpk_view_script_network): the display link runs.
    BOOL _scriptNetworkPending;
    BOOL _turnThisTick;
    BOOL _lastRenderOK;
    uint8_t _lastNativeAnimation;
    uint32_t _lastWidth;
    uint32_t _lastHeight;
    NSArray *_lastAnimated;
    NSArray *_lastCommands;
    // The touch that is down, as a WebDriver pointer input source of the page (Lean does the hit
    // test and decides user activation: WebScripts.performInput). UIKit owns its lifetime;
    // this weak identity keeps other or late callbacks out of the active sequence.
    __weak UITouch *_pointerTouch;
    // Browser mode: one-finger pan and pinch on the page; the fling after a pan (UIKit points
    // per ms, 0 when none) and the time of its last step.
    UIPanGestureRecognizer *_pagePan;
    UIPinchGestureRecognizer *_pagePinch;
    // The pinch while the fingers move (issue 1568): the frame on the screen is scaled about the
    // focus by Core Animation (the view's transform), with no engine call, no layout, no raster.
    // The scale stays after the end until the engine's frame at the new size is presented.
    CGPoint _pinchFocus;
    CGFloat _pinchScale, _pinchMin, _pinchMax;
    CFTimeInterval _pinchStart, _pinchLast, _pinchEnd;
    NSInteger _pinchUpdates;
    double _pinchMaxGapMs;
    BOOL _pinchSettling, _pinchAwaitFrame, _pinchDoneSeen;
    uint64_t _pinchPosted, _pinchGestures;
    // True while the engine's fling runs (bpk_view_fling_start, bpk_view_fling_step).
    BOOL _flinging;
    // A touch that stopped a fling (it goes no further), and whether the frame rate is the scroll
    // rate (kScrollPreferredHz) now.
    __weak UITouch *_flingStopTouch;
    BOOL _scrollRate;
    // The events of kTapsKey ({ms, phase, x, y}, sorted), nil without the argument or after a refusal.
    NSArray<NSDictionary *> *_touchScript;
    // A scripted drag in the async host (scriptedTouch:): the last point and time, the speed of
    // the last step (points per ms), and whether the pan has begun.
    CGPoint _scriptPanAt;
    CFTimeInterval _scriptPanTime;
    double _scriptPanVelocity;
    BOOL _scriptPanning;
    // kWebDriverNetworkKey: the client address and the port asked for; _webdriverMode is the mode
    // of the running endpoint ("network"), nil when none runs. The timer answers its requests.
    NSString *_webdriverClient;
    long _webdriverPort;
    NSString *_webdriverMode;
    NSTimer *_webdriverTimer;
    BOOL _reportedView;
    // kTraceKey is 1; the number of the next traced frame; the wall time at init.
    BOOL _trace;
    BOOL _memoryOwners;
    // kThreadCpuKey: on, and the CPU total of each thread id at the previous record.
    BOOL _threadCpu;
    NSMutableDictionary<NSNumber *, NSNumber *> *_threadCpuLast;
    unsigned long _traceFrame;
    CFTimeInterval _wallStart;
    // The snapshot times (kSnapshotAtKey, or kBubblePopSnapshotDefaultMs), the index of the next,
    // whether the option was given (file names window-MS.png), and the view time and page clock of
    // the last frame presented.
    NSArray<NSNumber *> *_snapshotTimes;
    NSUInteger _snapshotNext;
    BOOL _snapshotNamed;
    uint64_t _shownViewMs;
    uint64_t _shownPageClockMs;
    // The test option kGpuLoopKey in seconds (0: off), and whether the loop has started.
    double _gpuLoopAfter;
    BOOL _gpuLoop;
    // The label of the test options (kShaderTestKey, kGpuLoopKey); nil when none is set.
    UILabel *_testLabel;
    // The launch argument kFrameLatencyKey as given (0: none), and whether its line was printed.
    NSInteger _frameLatencyRequested;
    BOOL _reportedFrameLatency;
    // The scale rule (kAnimationScaleKey): the cap as a zoom unit (0: the rule is off), and the
    // last reply's nextZoomUnit (0: none yet).
    uint32_t _animationZoomUnit;
    uint32_t _nextZoomUnit;
    BOOL _reportedAnimationScale;
    // A presentation turn with `full` has been answered (takeTurn:full:).
    BOOL _fullTurnSent;
    // kFrameStatsKey is 1; the frameClass counts of the open record period.
    BOOL _frameStats;
    NSMutableDictionary<NSString *, NSNumber *> *_statFrameClass;
    // The `audio` field of the last turn answer (the page's real-time audio contexts); nil before
    // an answer has it.
    NSArray *_audio;
    // Layers are on (kLayersKey absent or 1).
    BOOL _layers;
    // A memory warning came since the last render call (layerLimits.memoryWarning).
    BOOL _memoryWarning;
    id _memoryObserver;
    id _surfaceObserver;
    id _textSizeObserver;
    // bpk_view_layer_policy at the start of the record period (plainRedraws, forgotAll).
    double _layerPlainBase;
    double _layerForgotBase;
    // bpk_view_layer_stats after the last render, and at the start of the record period.
    double _layerNow[kLayerStats];
    double _layerBase[kLayerStats];
    // The largest op count of one composite frame, and the largest textureBytes, in the period.
    double _layerOpsMax;
    double _layerTexturePeak;
    // The fallback reason counts at the start of the record period.
    NSDictionary<NSString *, NSNumber *> *_layerReasonsBase;
    // The preferred display rate for animation in Hz (kDisplayHzKey, readDisplayHz).
    int _displayHz;
    // The start line (BubblePopStartup.h): the first render's stages, and whether it was printed.
    double _startSplit[kStartupSplit];
    BOOL _haveStartSplit;
    BOOL _startPrinted;
    // The frame time rule (kFrameTimeKey) and its one origin (0: no frame presented yet).
    int _frameTimeMode;
    CFTimeInterval _frameOrigin;
    // The last display link tick: timestamp and targetTimestamp (0: no tick yet).
    CFTimeInterval _tickTimestamp;
    CFTimeInterval _tickTarget;
    // The last frame time and the last script turn time (floors: time never goes back).
    uint64_t _lastFrameTimeMs;
    uint64_t _lastTurnTimeMs;
    // The frame time of the last frame that the engine made (result 1), and whether there is one.
    uint64_t _lastMadeTimeMs;
    BOOL _haveMadeTime;
    // Record period: steps of the frame time between made frames (count, smallest, largest), the
    // largest callback delay after the tick's timestamp (ms), and the last tick interval (ms).
    int _statSteps;
    uint64_t _statStepMin;
    uint64_t _statStepMax;
    double _statLateMax;
    double _tickIntervalMs;
    // UITouch.tapCount of the touch that pointer:at: sends next (touchesBegan, touchesEnded).
    NSUInteger _touchTapCount;
}
// The UITextInput protocol declares these two properties; the view stores them.
@synthesize inputDelegate = _inputDelegate;
@synthesize markedTextStyle = _markedTextStyle;

/// The Keychain item of the bookmarks pod's access token (a generic password, this device only).
static NSDictionary *podTokenQuery(void) {
    return @{(__bridge id)kSecClass: (__bridge id)kSecClassGenericPassword,
             (__bridge id)kSecAttrService: @"org.foafnaut.bookmarks-pod",
             (__bridge id)kSecAttrAccount: @"access-token"};
}

/// The saved token, or nil.
static NSString *readPodToken(void) {
    NSMutableDictionary *query = [podTokenQuery() mutableCopy];
    query[(__bridge id)kSecReturnData] = @YES;
    query[(__bridge id)kSecMatchLimit] = (__bridge id)kSecMatchLimitOne;
    CFTypeRef found = NULL;
    OSStatus status = SecItemCopyMatching((__bridge CFDictionaryRef)query, &found);
    if (status != errSecSuccess || !found) {
        if (status != errSecItemNotFound)
            fprintf(stderr, "{\"bubblepopPod\":{\"keychainRead\":%d}}\n", (int)status);
        return nil;
    }
    NSData *data = (__bridge_transfer NSData *)found;
    return [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding];
}

/// Saves the token; an empty one deletes the item. Writes the status, never the token.
static void savePodToken(NSString *token) {
    OSStatus status = SecItemDelete((__bridge CFDictionaryRef)podTokenQuery());
    if (status != errSecSuccess && status != errSecItemNotFound)
        fprintf(stderr, "{\"bubblepopPod\":{\"keychainDelete\":%d}}\n", (int)status);
    if (token.length == 0) return;
    NSMutableDictionary *item = [podTokenQuery() mutableCopy];
    item[(__bridge id)kSecValueData] = [token dataUsingEncoding:NSUTF8StringEncoding];
    item[(__bridge id)kSecAttrAccessible] = (__bridge id)kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly;
    status = SecItemAdd((__bridge CFDictionaryRef)item, NULL);
    fprintf(stderr, "{\"bubblepopPod\":{\"keychainSave\":%d}}\n", (int)status);
}

/// The page's audio goes to the engine's CoreAudio sink (formal/lean4/ffi/audio_sink.c, the
/// RemoteIO unit on iOS). The playback category plays with the ring/silent switch on. iOS has no
/// device API in C, so the session's rate and output latency go to the engine in its environment:
/// FOAFNAUT_AUDIO_RATE and FOAFNAUT_AUDIO_LATENCY (seconds). Set before the engine starts a page.
static void prepareAudio(void) {
    AVAudioSession *session = AVAudioSession.sharedInstance;
    NSError *error = nil;
    if (![session setCategory:AVAudioSessionCategoryPlayback error:&error] ||
        ![session setActive:YES error:&error]) {
        fprintf(stderr, "{\"bubblepopAudio\":\"session\",\"error\":\"%s\"}\n",
            error.localizedDescription.UTF8String ?: "");
        return;
    }
    setenv("FOAFNAUT_AUDIO_SINK", "coreaudio", 0);
    // Launch option for measured runs (issue 1528): -BubblePopSound off|on. The engine reads
    // FOAFNAUT_SOUND (WebAudioRun.soundLaunch) and decides; it wins over the saved Settings value.
    NSString *sound = [NSUserDefaults.standardUserDefaults stringForKey:@"BubblePopSound"];
    if ([sound isEqualToString:@"off"] || [sound isEqualToString:@"on"]) {
        setenv("FOAFNAUT_SOUND", sound.UTF8String, 1);
        fprintf(stderr, "{\"bubblepopAudio\":\"launchSound\",\"sound\":\"%s\"}\n", sound.UTF8String);
    }
    char value[64];
    snprintf(value, sizeof value, "%.0f", session.sampleRate);
    setenv("FOAFNAUT_AUDIO_RATE", value, 1);
    snprintf(value, sizeof value, "%.6f", session.outputLatency + session.IOBufferDuration);
    setenv("FOAFNAUT_AUDIO_LATENCY", value, 1);
    fprintf(stderr, "{\"bubblepopAudio\":\"session\",\"rate\":%.0f,\"outputLatency\":%.4f,\"ioBuffer\":%.4f}\n",
        session.sampleRate, session.outputLatency, session.IOBufferDuration);
}

+ (Class)layerClass {
    return CAMetalLayer.class;
}

- (instancetype)initWithDocument:(NSString *)document {
    self = [super initWithFrame:CGRectZero];
    if (self) {
        BubblePopStartupMark(kStartupViewCreate);
        _marked = NSMakeRange(NSNotFound, 0);
        _fieldText = @"";
        static dispatch_once_t audioOnce;
        dispatch_once(&audioOnce, ^{
            lean_internal_set_thread_stack_size((size_t)64 << 20);
            prepareAudio();
        });
        BubblePopStartupMark(kStartupAudioReady);
        self.multipleTouchEnabled = NO;
        _host = bpk_view_create();
        if (!_host) return nil;
        // Fonts for page text and the browser chrome (issue 1473): without them the engine draws
        // all text with its built-in font. The host writes a JSON line when the folder is missing.
        NSString *fonts = [NSBundle.mainBundle.resourcePath stringByAppendingPathComponent:@"fonts"];
        if (fonts) bpk_view_set_font_dir(_host, fonts.fileSystemRepresentation);
        // The offline page (issue 1473): Particle Rex, shown at foafnaut://offline and when a
        // server cannot be reached. The engine decides when; the host gives the folder's bytes.
        NSString *offline = [NSBundle.mainBundle.resourcePath stringByAppendingPathComponent:@"particle-rex"];
        if (offline && bpk_view_set_offline_page(_host, offline.fileSystemRepresentation) != 1)
            fprintf(stderr, "{\"bubblepopOffline\":\"notSet\",\"path\":\"%s\"}\n", offline.UTF8String);
        NSString *podToken = readPodToken();
        if (podToken.length) bpk_view_set_pod_token(podToken.UTF8String);
        // Persistent cookies outlive the app session (issue 1473): <Application Support>/Foafnaut.
        NSURL *support = [NSFileManager.defaultManager URLsForDirectory:NSApplicationSupportDirectory
                                                              inDomains:NSUserDomainMask].firstObject;
        if (support) bpk_view_set_profile_dir(_host, [support URLByAppendingPathComponent:@"Foafnaut"].fileSystemRepresentation);
        _shaderTestState = -1;
        [self setShaderTest];
        _frameLatencyRequested = [NSUserDefaults.standardUserDefaults integerForKey:kFrameLatencyKey];
        if (_frameLatencyRequested >= 1 && _frameLatencyRequested <= 3)
            bpk_view_set_frame_latency(_host, (uint32_t)_frameLatencyRequested);
        [self readLayers];
        [self readTlsRoots];
        [self readBuildCommit];
        [self readTextSizeCategory];
        [self readAnimationScale];
        [self readDisplayHz];
        [self readFrameTime];
        _frameStats = [NSUserDefaults.standardUserDefaults integerForKey:kFrameStatsKey] == 1;
        _statFrameClass = [NSMutableDictionary dictionary];
        [self readTouchScript];
        [self readWebDriver];
        _wallStart = CACurrentMediaTime();
        [self readTraceOptions];
        double loopAfter = [NSUserDefaults.standardUserDefaults doubleForKey:kGpuLoopKey];
        _gpuLoopAfter = isfinite(loopAfter) && loopAfter > 0 ? loopAfter : 0;
        [self updateTestLabel];
        _document = [document copy];
        CAMetalLayer *metal = (CAMetalLayer *)self.layer;
        metal.pixelFormat = MTLPixelFormatBGRA8Unorm;
        metal.framebufferOnly = YES;
        metal.opaque = YES;
        __weak BubblePopView *weakSelf = self;
        _surfaceObserver = [NSNotificationCenter.defaultCenter
            addObserverForName:UIApplicationDidBecomeActiveNotification object:nil
            queue:NSOperationQueue.mainQueue usingBlock:^(NSNotification *note) {
                (void)note;
                BubblePopView *view = weakSelf;
                if (view && view->_host && view.window) {
                    [view invalidatePresentedSurface];
                    [view setNeedsLayout];
                }
            }];
        // A change of the system text size: the fact goes to the view host now; the app is active
        // again after the change in Settings, and the frame of that observer uses the new size.
        _textSizeObserver = [NSNotificationCenter.defaultCenter
            addObserverForName:UIContentSizeCategoryDidChangeNotification object:nil
            queue:NSOperationQueue.mainQueue usingBlock:^(NSNotification *note) {
                (void)note;
                [weakSelf readTextSizeCategory];
            }];
        BubblePopStartupMark(kStartupEngineReady);
    }
    return self;
}

/// Gives the view host the system text size: the Dynamic Type category (public UIKit API,
/// UIApplication.preferredContentSizeCategory), issue 1568.
- (void)readTextSizeCategory {
    UIContentSizeCategory category = UIApplication.sharedApplication.preferredContentSizeCategory;
    bpk_set_os_text_category(category.UTF8String);
}

/// Reads the test option kShaderTestKey and gives it to the view host. A name that the host does
/// not know prints the console line with "applied":false at once.
- (void)setShaderTest {
    NSString *name = [NSUserDefaults.standardUserDefaults stringForKey:kShaderTestKey];
    if (name.length == 0) return;
    if (bpk_view_set_shader_test(_host, name.UTF8String) == 1) {
        _shaderTest = [name copy];
        return;
    }
    NSString *line = jsonString(@{@"bubblepopShaderTest": name, @"applied": @NO,
        @"reason": @"name not known; known: flat, tile-only, arrays-only, depth8, one-sample"});
    fprintf(stderr, "%s\n", line ? line.UTF8String : "{\"bubblepopShaderTest\":\"unencodable\"}");
}

/// Prints the console line of the shader test when its result changes (the first shader made, or
/// a new shader from the engine with another result).
- (void)reportShaderTest {
    if (!_shaderTest) return;
    char note[160] = {0};
    int32_t state = bpk_view_shader_test(_host, note, sizeof note);
    if (state < 0 || state == _shaderTestState) return;
    _shaderTestState = state;
    NSString *line = jsonString(@{@"bubblepopShaderTest": _shaderTest, @"applied": @(state == 1),
        @"reason": [NSString stringWithUTF8String:note] ?: @""});
    fprintf(stderr, "%s\n", line ? line.UTF8String : "{\"bubblepopShaderTest\":\"unencodable\"}");
}

/// Gives the host the source commit of this build (Info.plist key FoafnautSourceCommit, written
/// by tools/ios/build_device_lib.py step_app) for the "Build:" line of Settings. A missing key or
/// an unexpanded "$(...)" value gives nothing, and Settings shows "Build: unknown".
- (void)readBuildCommit {
    NSString *commit = [NSBundle.mainBundle objectForInfoDictionaryKey:@"FoafnautSourceCommit"];
    if (![commit isKindOfClass:NSString.class] || !commit.length || [commit hasPrefix:@"$("]) {
        fprintf(stderr, "{\"bubblepopBuild\":{\"commit\":\"unknown\"}}\n");
        return;
    }
    bpk_view_set_build_commit(commit.UTF8String);
    fprintf(stderr, "{\"bubblepopBuild\":{\"commit\":\"%s\"}}\n", commit.UTF8String);
    fflush(stderr);
}

/// Reads kTlsRootsKey and gives it to the view host before any network load.
- (void)readTlsRoots {
    NSString *requested = [NSUserDefaults.standardUserDefaults stringForKey:kTlsRootsKey];
    // With no launch argument the saved Settings choice (read with the profile) stays in use.
    if (!requested.length) {
        fprintf(stderr, "{\"bubblepopTlsRoots\":{\"requested\":\"\",\"used\":\"settings\"}}\n");
        return;
    }
    const char *name = requested.UTF8String;
    int32_t answer = bpk_view_set_tls_roots(name);
    if (answer < 0) {
        name = "platform";
        bpk_view_set_tls_roots(name);
    }
    fprintf(stderr, "{\"bubblepopTlsRoots\":{\"requested\":\"%s\",\"used\":\"%s\",\"answer\":%d}}\n",
        requested.length ? requested.UTF8String : "", name, answer);
    fflush(stderr);
}

/// Reads kLayersKey: absent → layers (the default), 0 → the plain path, 1 → layers, another
/// value → the default. Prints {"bubblepopLayers":{"requested","used","path","why"}}.
- (void)readLayers {
    id value = [NSUserDefaults.standardUserDefaults objectForKey:kLayersKey];
    NSInteger requested = value ? [NSUserDefaults.standardUserDefaults integerForKey:kLayersKey] : -1;
    const char *why;
    if (requested == 0) {
        _layers = NO;
        why = "launch argument -BubblePopLayers 0";
    } else if (requested == 1) {
        _layers = YES;
        why = "launch argument -BubblePopLayers 1";
    } else {
        _layers = YES;
        why = value ? "default (launch argument not 0 or 1, ignored)" : "default";
    }
    int32_t used = bpk_view_set_layers(_host, _layers ? 1 : 0);
    fprintf(stderr, "{\"bubblepopLayers\":{\"requested\":%ld,\"used\":%d,\"path\":\"%s\",\"why\":\"%s\"}}\n",
        (long)requested, _layers && used == 1 ? 1 : 0, _layers ? "layers" : "plain", why);
    fflush(stderr);
    if (!_layers) return;
    id pool = [NSUserDefaults.standardUserDefaults volatileDomainForName:NSArgumentDomain][kTexturePoolKey];
    if (pool) {
        NSInteger asked = [pool respondsToSelector:@selector(integerValue)] ? [pool integerValue] : -1;
        int32_t usedMiB = asked >= 0 && asked <= 64 ? bpk_view_set_texture_pool(_host, (uint32_t)asked) : -2;
        fprintf(stderr, "{\"bubblepopTexturePool\":{\"askedMiB\":%ld,\"usedMiB\":%d}}\n", (long)asked, usedMiB);
    }
    for (int i = 0; i < kLayerStats; i++) _layerNow[i] = _layerBase[i] = 0;
    _layerNow[kLayerGpuRaster] = _layerNow[kLayerGpuComposite] = -1;
    _layerReasonsBase = @{};
    __weak BubblePopView *weakSelf = self;
    _memoryObserver = [NSNotificationCenter.defaultCenter
        addObserverForName:UIApplicationDidReceiveMemoryWarningNotification object:nil
        queue:NSOperationQueue.mainQueue usingBlock:^(NSNotification *note) {
            (void)note;
            BubblePopView *view = weakSelf;
            if (view) view->_memoryWarning = YES;
        }];
}

/// The device state of the next request's layerLimits (record 8.6), with layers only: available
/// memory, a memory warning since the last call, Low Power Mode and the thermal state.
- (void)sendDeviceState {
    if (!_layers) return;
    NSProcessInfo *info = NSProcessInfo.processInfo;
    bpk_view_set_device_state(_host, (uint64_t)os_proc_available_memory(), _memoryWarning ? 1 : 0,
        info.lowPowerModeEnabled ? 1 : 0, (uint32_t)info.thermalState);
    _memoryWarning = NO;
}

- (void)dealloc {
    if (_memoryObserver) [NSNotificationCenter.defaultCenter removeObserver:_memoryObserver];
    if (_surfaceObserver) [NSNotificationCenter.defaultCenter removeObserver:_surfaceObserver];
    if (_textSizeObserver) [NSNotificationCenter.defaultCenter removeObserver:_textSizeObserver];
    [_displayLink invalidate];
    [_webdriverTimer invalidate];
    if (_async) bpk_async_destroy(_async);
    bpk_view_destroy(_host);
}

/// Invalidate presentation, not the document or its animation clock. UIKit can
/// expose the same-size layer again after detach or app foregrounding.
- (void)invalidatePresentedSurface {
    if (_async) {
        bpk_async_invalidate(_async);
        [self wakeAsync];
        return;
    }
    if (_asyncMode == 1) return;
    if (_host) bpk_view_invalidate_surface(_host);
    _needsRender = YES;
    _lastRenderOK = NO;
}

- (void)didMoveToWindow {
    [super didMoveToWindow];
    [self invalidatePresentedSurface];
    if (!self.window) {
        [_displayLink invalidate];
        _displayLink = nil;
    } else {
        [self setNeedsLayout];
    }
}

/// The label over the page while a test option is set, so that a picture changed by a test (a white
/// page from a shader test) is not read as a failure. One line for each option: "TEST: shader NAME"
/// (the name given, applied or not) and, once the loop has started, "TEST: GPU loop" (before that,
/// "TEST: GPU loop after N s"). No label when no test option is set.
- (void)updateTestLabel {
    NSMutableArray<NSString *> *lines = [NSMutableArray array];
    NSString *shader = [NSUserDefaults.standardUserDefaults stringForKey:kShaderTestKey];
    if (shader.length > 0) [lines addObject:[NSString stringWithFormat:@"TEST: shader %@", shader]];
    if (_gpuLoop) [lines addObject:@"TEST: GPU loop"];
    else if (_gpuLoopAfter > 0)
        [lines addObject:[NSString stringWithFormat:@"TEST: GPU loop after %g s", _gpuLoopAfter]];
    if (lines.count == 0) return;
    if (!_testLabel) {
        _testLabel = [[UILabel alloc] initWithFrame:CGRectZero];
        _testLabel.font = [UIFont systemFontOfSize:12];
        _testLabel.textColor = UIColor.whiteColor;
        _testLabel.backgroundColor = [UIColor colorWithWhite:0 alpha:0.6];
        _testLabel.numberOfLines = 0;
        _testLabel.userInteractionEnabled = NO;
        [self addSubview:_testLabel];
    }
    _testLabel.text = [lines componentsJoinedByString:@"\n"];
    [self placeTestLabel];
}

/// Puts the test label at the top left, inside the safe area.
- (void)placeTestLabel {
    if (!_testLabel) return;
    [_testLabel sizeToFit];
    UIEdgeInsets safe = self.safeAreaInsets;
    CGRect frame = _testLabel.frame;
    frame.origin = CGPointMake(safe.left + 4, safe.top + 4);
    _testLabel.frame = frame;
    [self bringSubviewToFront:_testLabel];
}

- (void)safeAreaInsetsDidChange {
    [super safeAreaInsetsDidChange];
    [self placeTestLabel];
}

- (void)layoutSubviews {
    [super layoutSubviews];
    [self placeTestLabel];
    if ([self asyncLoop]) {
        [self wakeAsync];
        return;
    }
    // In the GPU loop only the display link draws. Layout also restarts it after reattachment.
    if (_gpuLoop) {
        [self startGpuLoopDisplayLink];
        return;
    }
    _needsRender = YES;
    [self drawFrame];
}

/// Starts the GPU loop (kGpuLoopKey) when its time has come and a frame was presented: prints the
/// console line, changes the label, and makes sure the display link runs, at kDisplayMaximumHz.
- (void)startGpuLoopIfDueAt:(uint64_t)time {
    if (_gpuLoop || _gpuLoopAfter <= 0 || !_lastRenderOK || (double)time < _gpuLoopAfter * 1000.0) return;
    _gpuLoop = YES;
    fprintf(stderr, "{\"bubblepopGpuLoop\":\"start\",\"afterSeconds\":%g}\n", _gpuLoopAfter);
    [self updateTestLabel];
    [self startGpuLoopDisplayLink];
    [self resetPeriod];
}

- (void)startGpuLoopDisplayLink {
    if (!self.window) return;
    [self endIdle];
    if (!_displayLink) {
        _displayLink = [CADisplayLink displayLinkWithTarget:self selector:@selector(displayFrame:)];
        _lastTickTimestamp = 0;
        [_displayLink addToRunLoop:NSRunLoop.mainRunLoop forMode:NSRunLoopCommonModes];
    }
    _displayLink.preferredFrameRateRange =
        CAFrameRateRangeMake(kDisplayMinimumHz, kDisplayMaximumHz, kDisplayMaximumHz);
}

/// One tick of the GPU loop: no turn, no engine call, no idle rule; the last scene is drawn again.
/// The record keeps its fields: turns 0, engineMsMean 0, presentationMsMean 0.
- (void)drawGpuLoopFrameWidth:(uint32_t)width height:(uint32_t)height {
    CFTimeInterval frameStart = CACurrentMediaTime();
    int32_t result = bpk_view_redraw(_host);
    [self recordFrameFrom:frameStart presented:frameStart width:width height:height];
    _lastRenderOK = result > 0;
}

static NSString *jsonString(NSDictionary *request) {
    NSData *data = [NSJSONSerialization dataWithJSONObject:request options:0 error:NULL];
    return data ? [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding] : nil;
}

static id takeJSONReply(char *reply, void (*releaseReply)(void *)) {
    if (!reply) return nil;
    NSData *data = [NSData dataWithBytes:reply length:strlen(reply)];
    releaseReply(reply);
    return [NSJSONSerialization JSONObjectWithData:data options:0 error:NULL];
}

- (NSDictionary *)query:(NSDictionary *)request html:(NSString *)html
                   width:(uint32_t)width height:(uint32_t)height {
    NSString *encoded = jsonString(request);
    if (!encoded) return nil;
    id result = takeJSONReply(bpk_view_query(_host, html.UTF8String, encoded.UTF8String, width, height),
        web_render_free);
    return [result isKindOfClass:NSDictionary.class] ? result : nil;
}

/// Apply the already validated reply. Full start and initial presentation turns
/// carry all commands. Other turns replace them only when `changed` is true.
- (void)takeTurn:(NSDictionary *)turn full:(BOOL)full {
    if (!turn) return;
    _needsRender = YES;
    _scriptWake = [turn[@"nextWake"] isKindOfClass:NSNumber.class] ? turn[@"nextWake"] : nil;
    _scriptClock = [turn[@"clock"] unsignedLongLongValue];
    if (turn[@"animated"]) _animated = turn[@"animated"];
    if (turn[@"audio"]) _audio = turn[@"audio"];
    if (full || [turn[@"changed"] boolValue]) _commands = turn[@"commands"];
    for (NSString *line in turn[@"logs"])
        fprintf(stderr, "{\"bubblepopLog\":%s}\n", jsonString(@{@"l": line}).UTF8String);
}

/// The validated start belongs to a new realm. Keep its clock offset separate
/// from the first-frame origin, which also serves the view's animation clock.
- (void)installScriptStart:(NSDictionary *)start viewTime:(uint64_t)viewTime {
    _scriptStartViewTimeMs = viewTime;
    _scriptSession = start[@"session"];
    _scriptInitialClock = [start[@"clock"] unsignedLongLongValue];
    _fullTurnSent = NO;
    [self takeTurn:start full:YES];
    if (!(_frameOrigin > 0)) BubblePopStartupMark(kStartupSessionStarted);
    [self startWebDriver];
}

static void logRuntimeError(NSString *problem) {
    NSString *line = jsonString(@{@"bubblepopRuntime": problem});
    if (line) fprintf(stderr, "%s\n", line.UTF8String);
}

/// A nil event drains the bounded queue after the first successful presentation.
- (void)submitTouch:(NSDictionary *)event width:(uint32_t)width height:(uint32_t)height
            zoomUnit:(uint32_t)zoomUnit {
    NSString *encoded = event ? jsonString(event) : nil;
    if (event && !encoded) return;
    uint64_t admittedAt = [self turnTimeMs];
    const char *html = _scriptSession ? NULL : _document.UTF8String;
    id answer = takeJSONReply(bpk_view_touch(_host, html, encoded.UTF8String,
        width, height, zoomUnit, self.permitAudioWithoutActivation), bpk_view_runtime_free);
    if ([answer isKindOfClass:NSDictionary.class] && answer[@"error"]) {
        logRuntimeError(answer[@"error"]);
        return;
    }
    if (![answer isKindOfClass:NSArray.class]) return;
    BOOL update = NO;
    for (NSDictionary *receipt in answer) {
        NSDictionary *touch = receipt[@"event"];
        NSDictionary *start = receipt[@"start"];
        NSDictionary *turn = receipt[@"turn"];
        if (start) {
            uint64_t after = [start[@"afterMs"] unsignedLongLongValue];
            uint64_t viewTime = after > UINT64_MAX - admittedAt ? UINT64_MAX : admittedAt + after;
            [self installScriptStart:start[@"turn"] viewTime:viewTime];
        }
        if (turn) [self takeTurn:turn full:NO];
        update |= start != nil || turn != nil;
        NSString *problem = receipt[@"error"];
        [self reportTouch:touch turn:turn ?: (problem ? @{@"error": problem} : nil)
            ms:[receipt[@"ms"] doubleValue]];
    }
    if (update) [self setNeedsLayout];
}

/// Send UIKit's ordered touch actions and the original callback timestamp to
/// the document's first-frame transport, even when the document has no realm.
- (void)pointer:(BubblePopTouchKind)kind at:(CGPoint)point timestamp:(NSTimeInterval)timestamp
       scripted:(BOOL)scripted {
    if (_gpuLoop || !_host) return;
    if ([self asyncLoop]) {
        uint32_t taps = scripted ? 1 : (uint32_t)MIN(_touchTapCount, (NSUInteger)255);
        _touchTapCount = 0;
        if (_async) bpk_async_touch(_async, (uint32_t)kind, point.x, point.y, timestamp, taps);
        [self wakeAsync];
        return;
    }
    CGFloat scale = [self renderScale];
    uint32_t width = (uint32_t)ceil(self.bounds.size.width * scale);
    uint32_t height = (uint32_t)ceil(self.bounds.size.height * scale);
    // The browser chrome first (address_input, then the page's links): the engine decides. A
    // down or up carries UIKit's tap count (a double tap selects a word in the address field, a
    // triple tap all of it: WebShell.Shell.placeClicks). A scripted touch is one tap.
    uint32_t taps = scripted ? 1 : (uint32_t)MIN(_touchTapCount, (NSUInteger)255);
    _touchTapCount = 0;
    if (self.browserChrome && [self browserInput:kind x:point.x y:point.y key:0 flags:taps]) return;
    NSDictionary *event = BubblePopTouchInput(kind, point.x, point.y, timestamp, scripted);
    if (event) [self submitTouch:event width:width height:height zoomUnit:(uint32_t)lround(scale * 100.0)];
}

- (void)setBrowserChrome:(BOOL)browserChrome {
    _browserChrome = browserChrome;
    // 2: the chrome, started on the bundled page (startOnBundledPage); 1: on the new tab page.
    if (_host) bpk_view_set_browser(_host, browserChrome ? (self.startOnBundledPage ? 2 : 1) : 0);
    [self installPageGestures:browserChrome];
    [self installLongPress:browserChrome];
}

- (void)setStartOnBundledPage:(BOOL)startOnBundledPage {
    _startOnBundledPage = startOnBundledPage;
    if (_host && _browserChrome) bpk_view_set_browser(_host, startOnBundledPage ? 2 : 1);
}

/// One input for the engine's browser chrome (bpk_view_input). Answers YES when the page must
/// not get it: the chrome took it, or a navigation replaced the document.
- (BOOL)browserInput:(uint32_t)kind x:(double)x y:(double)y key:(int32_t)key flags:(uint32_t)flags {
    if (!_host || !self.browserChrome) return NO;
    if ([self asyncLoop]) {
        // Keys only: touches go through pointer:at: (bpk_async_touch).
        if (_async) bpk_async_key(_async, kind, key, flags);
        [self wakeAsync];
        return YES;
    }
    BOOL wasFocused = _addressFocused;
    [self fieldWillChange:wasFocused];
    uint32_t bits = bpk_view_input(_host, kind, x, y, key, flags);
    if (bits & kBrowserLoading) {
        _navigationLoading = YES;
        fprintf(stderr, "{\"bubblepopNavigation\":\"loading\"}\n");
    }
    [self fieldDidChange:wasFocused || (bits & kBrowserAddressFocused)];
    if (bits & kBrowserNavigated) [self takeNavigatedDocument];
    // A load in progress must restart the display link: the link polls the navigation thread
    // (pollNavigation). Without this, an idle view never took the loaded document (issue 1473).
    if (bits & (kBrowserRedraw | kBrowserNavigated | kBrowserLoading)) {
        _needsRender = YES;
        [self setNeedsLayout];
    }
    [self showKeyboard:(bits & kBrowserAddressFocused) != 0];
    if (bits & kBrowserHostAction) [self takeHostAction];
    return (bits & (kBrowserConsumed | kBrowserNavigated)) != 0;
}

/// The document that the navigation committed replaces the old one. The next frame starts it
/// (bpk_view_document_start), with a new realm and a new clock.
- (void)takeNavigatedDocument {
    NSDictionary *next = takeJSONReply(bpk_view_document(_host), bpk_view_runtime_free);
    if (![next isKindOfClass:NSDictionary.class] || ![next[@"source"] isKindOfClass:NSString.class] ||
        ![next[@"url"] isKindOfClass:NSString.class]) {
        logRuntimeError(@"the navigation gave no document");
        return;
    }
    _document = [next[@"source"] copy];
    self.documentURL = next[@"url"];
    _started = NO;
    _scriptSession = nil;
    _scriptNetworkPending = NO;
    _scriptWake = nil;
    _scriptInitialClock = 0;
    _scriptClock = 0;
    _scriptStartViewTimeMs = 0;
    _animated = nil;
    _commands = nil;
    _audio = nil;
    _fullTurnSent = NO;
    _pointerTouch = nil;
    _lastRenderOK = NO;
}

/// UIKit shows the software keyboard while the engine's address field has the focus.
- (void)showKeyboard:(BOOL)focused {
    _addressFocused = focused;
    if (!focused) {
        _marked = NSMakeRange(NSNotFound, 0);
        _pageMarkedText = nil;
        _pasteGranted = NO;
        _grantedPaste = nil;
    }
    if (focused && !self.isFirstResponder) [self becomeFirstResponder];
    else if (!focused && self.isFirstResponder) [self resignFirstResponder];
}

- (BOOL)canBecomeFirstResponder {
    return _addressFocused;
}

// Command-V, C, X and A of a hardware keyboard reach the first responder as paste:, copy:, cut:
// and selectAll: (UIResponderStandardEditActions). Each goes to the engine as the same key fact
// (HID usage, Command); the engine decides the edit, and asks for the pasteboard for a paste.
- (BOOL)canPerformAction:(SEL)action withSender:(id)sender {
    if (_addressFocused && (action == @selector(paste:) || action == @selector(copy:) ||
                            action == @selector(cut:) || action == @selector(selectAll:))) return YES;
    return [super canPerformAction:action withSender:sender];
}

- (void)editKey:(int32_t)usage {
    [self browserInput:kBrowserKey x:0 y:0 key:usage flags:2];
}

// A paste: from the edit menu, the keyboard's paste key or Command-V is a paste that the person
// started with a system control, so iOS 16 and later let the app read the pasteboard here with no
// prompt (issue 1555). The text waits for the engine's paste host action (takeHostAction).
- (void)paste:(id)sender {
    [self grantPaste:UIPasteboard.generalPasteboard.string];
    [self editKey:UIKeyboardHIDUsageKeyboardV];
}
- (void)copy:(id)sender { [self editKey:UIKeyboardHIDUsageKeyboardC]; }
- (void)cut:(id)sender { [self editKey:UIKeyboardHIDUsageKeyboardX]; }
- (void)selectAll:(id)sender { [self editKey:UIKeyboardHIDUsageKeyboardA]; }

// The copy of the address field that UITextInput reads. The engine's indexes count Unicode
// scalar values; UIKit's count UTF-16 code units (BubblePopTextIndex.h converts).
- (void)refreshField {
    NSDictionary *field = _async ? takeJSONReply(bpk_async_address_field(_async), bpk_view_runtime_free)
        : (_host && _asyncMode != 1) ? takeJSONReply(bpk_view_address_field(_host), bpk_view_runtime_free) : nil;
    NSString *text = [field isKindOfClass:NSDictionary.class] && [field[@"address"] isKindOfClass:NSString.class]
        ? field[@"address"] : @"";
    NSUInteger cursor = [field[@"cursor"] isKindOfClass:NSNumber.class] ? [field[@"cursor"] unsignedIntegerValue] : 0;
    NSUInteger anchor = [field[@"anchor"] isKindOfClass:NSNumber.class] ? [field[@"anchor"] unsignedIntegerValue] : cursor;
    NSString *pageType = ([field isKindOfClass:NSDictionary.class] && [field[@"page"] isEqual:@YES] &&
                          [field[@"type"] isKindOfClass:NSString.class]) ? [field[@"type"] copy] : nil;
    BOOL typeChanged = !(pageType == _pageTextType || [pageType isEqualToString:_pageTextType]);
    _pageTextType = pageType;
    // The focus moved between the address field and a page control, or between two kinds of
    // page control: UIKit reads the keyboard type again.
    if (typeChanged && self.isFirstResponder) [self reloadInputViews];
    NSUInteger count = text.length;
    unichar *units = malloc(MAX(count, 1) * sizeof(unichar));
    [text getCharacters:units range:NSMakeRange(0, count)];
    _fieldText = [text copy];
    _fieldCursor = BubblePopUTF16Offset(units, count, cursor);
    _fieldAnchor = BubblePopUTF16Offset(units, count, anchor);
    free(units);
    if (NSMaxRange(_marked) > count) _marked = NSMakeRange(NSNotFound, 0);
}

/// The engine's index (Unicode scalar values) of a UTF-16 offset into the copy of the field.
- (uint32_t)scalarIndex:(NSUInteger)offset {
    NSUInteger count = _fieldText.length;
    unichar *units = malloc(MAX(count, 1) * sizeof(unichar));
    [_fieldText getCharacters:units range:NSMakeRange(0, count)];
    size_t index = BubblePopScalarIndex(units, count, offset);
    free(units);
    return (uint32_t)MIN(index, (size_t)UINT32_MAX);
}

/// A change of the address field that the text input system did not ask for (a touch, a
/// hardware key, the space-bar cursor, a navigation) is told to inputDelegate before and after,
/// so that UIKit reads the field again. A change it asked for is not told (UITextInput).
- (void)fieldWillChange:(BOOL)focused {
    if (!focused || _inputSystemEdit) return;
    [self.inputDelegate selectionWillChange:self];
    [self.inputDelegate textWillChange:self];
}

- (void)fieldDidChange:(BOOL)focused {
    if (!focused) return;
    [self refreshField];
    if (_inputSystemEdit) return;
    [self.inputDelegate textDidChange:self];
    [self.inputDelegate selectionDidChange:self];
}

/// The text input system sets the selection, or replaces a range (text not nil), by UTF-16
/// offsets. The engine decides the new field (bpk_view_address_select, op shellSelect).
- (void)selectFieldFrom:(NSUInteger)lo to:(NSUInteger)hi text:(NSString *)text {
    if (!_host || !_addressFocused) return;
    uint32_t a = [self scalarIndex:lo];
    uint32_t b = [self scalarIndex:hi];
    if ([self asyncLoop]) {
        // The engine's answer comes with a later tick (kAsyncFieldChanged); until then the copy
        // keeps the selection that UIKit set.
        if (!text) {
            _fieldAnchor = lo;
            _fieldCursor = hi;
        }
        if (_async) bpk_async_address_select(_async, a, b, text ? text.UTF8String : NULL);
        [self wakeAsync];
        return;
    }
    uint32_t bits = bpk_view_address_select(_host, a, b, text ? text.UTF8String : NULL);
    [self refreshField];
    if (bits & kBrowserRedraw) {
        _needsRender = YES;
        [self setNeedsLayout];
    }
}

// UIKeyInput: each code point goes as one text event (shellText), the space included; a new line
// is the Return key; deleteBackward is the Backspace key. The engine edits the field.
- (BOOL)hasText {
    return YES;
}

- (void)insertText:(NSString *)text {
    _pageMarkedText = nil;
    _inputSystemEdit = YES;
    _marked = NSMakeRange(NSNotFound, 0);
    NSData *utf32 = [text dataUsingEncoding:NSUTF32LittleEndianStringEncoding];
    const uint8_t *bytes = utf32.bytes;
    for (NSUInteger i = 0; i + 4 <= utf32.length; i += 4) {
        uint32_t point;
        memcpy(&point, bytes + i, 4);
        point = CFSwapInt32LittleToHost(point);
        if (point == '\n' || point == '\r') [self browserInput:kBrowserKey x:0 y:0 key:kHIDReturn flags:0];
        else [self browserInput:kBrowserText x:0 y:0 key:(int32_t)point flags:0];
    }
    _inputSystemEdit = NO;
}

- (void)deleteBackward {
    _inputSystemEdit = YES;
    _marked = NSMakeRange(NSNotFound, 0);
    [self browserInput:kBrowserKey x:0 y:0 key:kHIDBackspace flags:0];
    _inputSystemEdit = NO;
}

// UITextInput over the copy of the field.
- (NSString *)textInRange:(UITextRange *)range {
    if (![range isKindOfClass:BubblePopTextRange.class]) return nil;
    BubblePopTextRange *r = (BubblePopTextRange *)range;
    NSUInteger count = _fieldText.length;
    NSUInteger lo = MIN(r.lo, count), hi = MIN(r.hi, count);
    return [_fieldText substringWithRange:NSMakeRange(lo, hi - lo)];
}

- (void)replaceRange:(UITextRange *)range withText:(NSString *)text {
    if (![range isKindOfClass:BubblePopTextRange.class]) return;
    BubblePopTextRange *r = (BubblePopTextRange *)range;
    _inputSystemEdit = YES;
    [self selectFieldFrom:r.lo to:r.hi text:text ?: @""];
    _inputSystemEdit = NO;
}

- (UITextRange *)selectedTextRange {
    return [BubblePopTextRange from:_fieldAnchor to:_fieldCursor];
}

- (void)setSelectedTextRange:(UITextRange *)range {
    if (![range isKindOfClass:BubblePopTextRange.class]) return;
    BubblePopTextRange *r = (BubblePopTextRange *)range;
    _inputSystemEdit = YES;
    [self selectFieldFrom:r.lo to:r.hi text:nil];
    _inputSystemEdit = NO;
}

// Marked text (an input method): the engine puts it in the field at once; the view keeps its range
// so that the next marked text replaces it. unmarkText leaves the text in the field.
- (UITextRange *)markedTextRange {
    if (_marked.location == NSNotFound) return nil;
    return [BubblePopTextRange from:_marked.location to:NSMaxRange(_marked)];
}

- (void)setMarkedText:(NSString *)markedText selectedRange:(NSRange)selectedRange {
    // A page control: its copy here is empty, so each step of the composition would be typed
    // again. Keep it; unmarkText types it (issue 1518).
    if (_pageTextType) {
        _pageMarkedText = markedText.length ? [markedText copy] : nil;
        return;
    }
    NSString *text = markedText ?: @"";
    NSUInteger lo = _marked.location == NSNotFound ? MIN(_fieldAnchor, _fieldCursor) : _marked.location;
    NSUInteger hi = _marked.location == NSNotFound ? MAX(_fieldAnchor, _fieldCursor) : NSMaxRange(_marked);
    _inputSystemEdit = YES;
    [self selectFieldFrom:lo to:hi text:text];
    // The engine drops line breaks and controls: the marked range is what the field now holds.
    NSUInteger end = MAX(_fieldCursor, lo);
    _marked = text.length ? NSMakeRange(lo, end - lo) : NSMakeRange(NSNotFound, 0);
    if (text.length && NSMaxRange(selectedRange) <= _marked.length) {
        [self selectFieldFrom:lo + selectedRange.location to:NSMaxRange(selectedRange) + lo text:nil];
    }
    _inputSystemEdit = NO;
}

- (void)unmarkText {
    _marked = NSMakeRange(NSNotFound, 0);
    NSString *composed = _pageMarkedText;
    if (composed.length) [self insertText:composed];
    _pageMarkedText = nil;
}

- (UITextPosition *)beginningOfDocument {
    return [BubblePopTextPosition at:0];
}

- (UITextPosition *)endOfDocument {
    return [BubblePopTextPosition at:_fieldText.length];
}

- (UITextRange *)textRangeFromPosition:(UITextPosition *)fromPosition toPosition:(UITextPosition *)toPosition {
    if (![fromPosition isKindOfClass:BubblePopTextPosition.class] ||
        ![toPosition isKindOfClass:BubblePopTextPosition.class]) return nil;
    return [BubblePopTextRange from:((BubblePopTextPosition *)fromPosition).offset
                                 to:((BubblePopTextPosition *)toPosition).offset];
}

- (UITextPosition *)positionFromPosition:(UITextPosition *)position offset:(NSInteger)offset {
    if (![position isKindOfClass:BubblePopTextPosition.class]) return nil;
    NSInteger at = (NSInteger)((BubblePopTextPosition *)position).offset + offset;
    if (at < 0 || at > (NSInteger)_fieldText.length) return nil;
    return [BubblePopTextPosition at:(NSUInteger)at];
}

- (UITextPosition *)positionFromPosition:(UITextPosition *)position
                             inDirection:(UITextLayoutDirection)direction
                                  offset:(NSInteger)offset {
    BOOL back = direction == UITextLayoutDirectionLeft || direction == UITextLayoutDirectionUp;
    return [self positionFromPosition:position offset:back ? -offset : offset];
}

- (NSComparisonResult)comparePosition:(UITextPosition *)position toPosition:(UITextPosition *)other {
    NSUInteger a = [position isKindOfClass:BubblePopTextPosition.class] ? ((BubblePopTextPosition *)position).offset : 0;
    NSUInteger b = [other isKindOfClass:BubblePopTextPosition.class] ? ((BubblePopTextPosition *)other).offset : 0;
    return a < b ? NSOrderedAscending : a > b ? NSOrderedDescending : NSOrderedSame;
}

- (NSInteger)offsetFromPosition:(UITextPosition *)from toPosition:(UITextPosition *)toPosition {
    NSUInteger a = [from isKindOfClass:BubblePopTextPosition.class] ? ((BubblePopTextPosition *)from).offset : 0;
    NSUInteger b = [toPosition isKindOfClass:BubblePopTextPosition.class] ? ((BubblePopTextPosition *)toPosition).offset : 0;
    return (NSInteger)b - (NSInteger)a;
}

- (id<UITextInputTokenizer>)tokenizer {
    if (!_tokenizer) _tokenizer = [[UITextInputStringTokenizer alloc] initWithTextInput:self];
    return _tokenizer;
}

- (UITextPosition *)positionWithinRange:(UITextRange *)range farthestInDirection:(UITextLayoutDirection)direction {
    BOOL back = direction == UITextLayoutDirectionLeft || direction == UITextLayoutDirectionUp;
    return back ? range.start : range.end;
}

- (UITextRange *)characterRangeByExtendingPosition:(UITextPosition *)position
                                       inDirection:(UITextLayoutDirection)direction {
    BOOL back = direction == UITextLayoutDirectionLeft || direction == UITextLayoutDirectionUp;
    return [self textRangeFromPosition:position toPosition:back ? self.beginningOfDocument : self.endOfDocument];
}

- (NSWritingDirection)baseWritingDirectionForPosition:(UITextPosition *)position
                                          inDirection:(UITextStorageDirection)direction {
    return NSWritingDirectionLeftToRight;
}

- (void)setBaseWritingDirection:(NSWritingDirection)writingDirection forRange:(UITextRange *)range {
}

// Geometry: an approximation from the top of the view (the engine draws the field and its caret,
// and does not give their geometry to UIKit yet: https://github.com/danbri/factoidal-core/issues/1473).
// UIKit uses it for the space-bar cursor and the input method's candidate bar.
- (CGRect)caretRectForPosition:(UITextPosition *)position {
    NSUInteger offset = [position isKindOfClass:BubblePopTextPosition.class] ? ((BubblePopTextPosition *)position).offset : 0;
    CGFloat x = MIN(12.0 + kFloatingCursorStepPoints * (CGFloat)offset, MAX(self.bounds.size.width - 2.0, 0.0));
    return CGRectMake(x, 8.0, 2.0, 28.0);
}

- (CGRect)firstRectForRange:(UITextRange *)range {
    CGRect a = [self caretRectForPosition:range.start];
    CGRect b = [self caretRectForPosition:range.end];
    return CGRectMake(a.origin.x, a.origin.y, MAX(b.origin.x - a.origin.x, 2.0), a.size.height);
}

- (NSArray<UITextSelectionRect *> *)selectionRectsForRange:(UITextRange *)range {
    return @[];
}

- (UITextPosition *)closestPositionToPoint:(CGPoint)point {
    CGFloat steps = round((point.x - 12.0) / kFloatingCursorStepPoints);
    NSUInteger offset = steps <= 0 ? 0 : MIN((NSUInteger)steps, _fieldText.length);
    return [BubblePopTextPosition at:offset];
}

- (UITextPosition *)closestPositionToPoint:(CGPoint)point withinRange:(UITextRange *)range {
    BubblePopTextPosition *p = (BubblePopTextPosition *)[self closestPositionToPoint:point];
    if (![range isKindOfClass:BubblePopTextRange.class]) return p;
    BubblePopTextRange *r = (BubblePopTextRange *)range;
    return [BubblePopTextPosition at:MIN(MAX(p.offset, r.lo), r.hi)];
}

- (UITextRange *)characterRangeAtPoint:(CGPoint)point {
    NSUInteger at = ((BubblePopTextPosition *)[self closestPositionToPoint:point]).offset;
    return [BubblePopTextRange from:at to:MIN(at + 1, _fieldText.length)];
}

// The space-bar cursor (and the trackpad mode): each step of kFloatingCursorStepPoints is one
// Left or Right key, so the engine moves the caret by one grapheme cluster, as the arrow keys do.
- (void)beginFloatingCursorAtPoint:(CGPoint)point {
    _floatingStart = point;
    _floatingSteps = 0;
}

- (void)updateFloatingCursorAtPoint:(CGPoint)point {
    NSInteger wanted = (NSInteger)lround((point.x - _floatingStart.x) / kFloatingCursorStepPoints);
    while (_floatingSteps < wanted) {
        [self browserInput:kBrowserKey x:0 y:0 key:kHIDRightArrow flags:0];
        _floatingSteps++;
    }
    while (_floatingSteps > wanted) {
        [self browserInput:kBrowserKey x:0 y:0 key:kHIDLeftArrow flags:0];
        _floatingSteps--;
    }
}

- (void)endFloatingCursor {
    _floatingSteps = 0;
}

// Safari's address bar keyboard: the space bar (and so the space-bar cursor) and Go. No
// capitals, correction, spell checking or smart punctuation: an address is typed as it is.
- (UIKeyboardType)keyboardType {
    // A text control of the page: the keyboard of its type, as Safari gives it.
    if (_pageTextType) {
        if ([_pageTextType isEqualToString:@"url"]) return UIKeyboardTypeURL;
        if ([_pageTextType isEqualToString:@"tel"]) return UIKeyboardTypePhonePad;
        return UIKeyboardTypeDefault;
    }
    return UIKeyboardTypeWebSearch;
}

// A password control of the page: secure entry (no suggestions, no keyboard learning).
- (BOOL)isSecureTextEntry {
    return [_pageTextType isEqualToString:@"password"];
}

- (UITextAutocapitalizationType)autocapitalizationType {
    return UITextAutocapitalizationTypeNone;
}

- (UITextAutocorrectionType)autocorrectionType {
    return UITextAutocorrectionTypeNo;
}

- (UITextSpellCheckingType)spellCheckingType {
    return UITextSpellCheckingTypeNo;
}

- (UITextSmartQuotesType)smartQuotesType {
    return UITextSmartQuotesTypeNo;
}

- (UITextSmartDashesType)smartDashesType {
    return UITextSmartDashesTypeNo;
}

- (UITextSmartInsertDeleteType)smartInsertDeleteType {
    return UITextSmartInsertDeleteTypeNo;
}

- (UIReturnKeyType)returnKeyType {
    return UIReturnKeyGo;
}

/// The bar above the software keyboard: the iOS hide-keyboard button. It sends the Escape key; the
/// engine ends the address focus (and restores the address, as Escape does on the desktop), and
/// showKeyboard: then hides the keyboard. UIKit decides nothing here.
- (UIView *)inputAccessoryView {
    if (!_keyboardBar) {
        UIToolbar *bar = [[UIToolbar alloc] initWithFrame:CGRectMake(0, 0, 320, 44)];
        UIImage *icon = [UIImage systemImageNamed:@"keyboard.chevron.compact.down"];
        UIBarButtonItem *hide = [[UIBarButtonItem alloc] initWithImage:icon
                                                                 style:UIBarButtonItemStylePlain
                                                                target:self
                                                                action:@selector(hideKeyboardPressed)];
        hide.accessibilityLabel = @"Hide keyboard";
        UIBarButtonItem *space =
            [[UIBarButtonItem alloc] initWithBarButtonSystemItem:UIBarButtonSystemItemFlexibleSpace
                                                          target:nil
                                                          action:nil];
        // The system paste key (issue 1555): a paste from it shows no "Allow Paste" prompt.
        UIPasteControlConfiguration *pasteLook = [[UIPasteControlConfiguration alloc] init];
        pasteLook.displayMode = UIPasteControlDisplayModeIconAndLabel;
        pasteLook.cornerStyle = UIButtonConfigurationCornerStyleCapsule;
        UIPasteControl *pasteKey = [[UIPasteControl alloc] initWithConfiguration:pasteLook];
        pasteKey.frame = CGRectMake(0, 0, 96, 32);
        pasteKey.target = self;
        UIBarButtonItem *paste = [[UIBarButtonItem alloc] initWithCustomView:pasteKey];
        bar.items = @[ paste, space, hide ];
        [bar sizeToFit];
        _keyboardBar = bar;
    }
    return _keyboardBar;
}

/// The types that UIPasteControl in the keyboard bar accepts for this view (its target): text and
/// addresses. A getter, not the setter: the setter of a UIView also accepts drops.
- (UIPasteConfiguration *)pasteConfiguration {
    return [[UIPasteConfiguration alloc] initWithAcceptableTypeIdentifiers:@[ @"public.text", @"public.url" ]];
}

/// UIPasteControl (the paste key of the keyboard bar) gives the pasteboard items here, with no
/// prompt (issue 1555). The text then goes to the engine as a Command-V paste does.
- (void)pasteItemProviders:(NSArray<NSItemProvider *> *)itemProviders {
    NSItemProvider *provider = itemProviders.firstObject;
    if (!provider) return;
    __weak BubblePopView *weakSelf = self;
    void (^deliver)(NSString *) = ^(NSString *text) {
        dispatch_async(dispatch_get_main_queue(), ^{
            BubblePopView *view = weakSelf;
            if (!view || !view->_addressFocused) return;
            [view grantPaste:text];
            [view editKey:UIKeyboardHIDUsageKeyboardV];
        });
    };
    if ([provider canLoadObjectOfClass:NSString.class]) {
        [provider loadObjectOfClass:NSString.class
                  completionHandler:^(id<NSItemProviderReading> object, NSError *error) {
                      (void)error;
                      deliver([object isKindOfClass:NSString.class] ? (NSString *)object : nil);
                  }];
    } else if ([provider canLoadObjectOfClass:NSURL.class]) {
        [provider loadObjectOfClass:NSURL.class
                  completionHandler:^(id<NSItemProviderReading> object, NSError *error) {
                      (void)error;
                      deliver([object isKindOfClass:NSURL.class] ? ((NSURL *)object).absoluteString : nil);
                  }];
    }
}

/// Keeps the text of a paste that a system control started, for the next paste host action.
- (void)grantPaste:(NSString *)text {
    _pasteGranted = YES;
    _grantedPaste = [text copy];
    _grantedPasteAt = CACurrentMediaTime();
}

- (void)hideKeyboardPressed {
    [self browserInput:kBrowserKey x:0 y:0 key:kHIDEscape flags:0];
}

/// A hardware keyboard: the keys that UIKeyInput does not give (arrows, Home, End, forward Delete,
/// Escape) go as key facts with their modifiers (bit 0 Shift, 1 Command, 2 Option, 3 Control).
- (void)pressesBegan:(NSSet<UIPress *> *)presses withEvent:(UIPressesEvent *)event {
    BOOL handled = NO;
    if (self.browserChrome && _addressFocused) {
        for (UIPress *press in presses) {
            UIKey *key = press.key;
            if (!key) continue;
            switch (key.keyCode) {
                case UIKeyboardHIDUsageKeyboardLeftArrow:
                case UIKeyboardHIDUsageKeyboardRightArrow:
                case UIKeyboardHIDUsageKeyboardHome:
                case UIKeyboardHIDUsageKeyboardEnd:
                case UIKeyboardHIDUsageKeyboardDeleteForward:
                case UIKeyboardHIDUsageKeyboardEscape: {
                    UIKeyModifierFlags m = key.modifierFlags;
                    uint32_t flags = ((m & UIKeyModifierShift) ? 1 : 0) | ((m & UIKeyModifierCommand) ? 2 : 0) |
                        ((m & UIKeyModifierAlternate) ? 4 : 0) | ((m & UIKeyModifierControl) ? 8 : 0);
                    [self browserInput:kBrowserKey x:0 y:0 key:(int32_t)key.keyCode flags:flags];
                    handled = YES;
                    break;
                }
                default:
                    break;
            }
        }
    }
    if (!handled) [super pressesBegan:presses withEvent:event];
}

/// The BubblePopJS steps of a turn ("instructions" of the reply) and their rate in steps per ms of
/// the turn's wall time, when the reply has that field.
static void addRate(NSMutableDictionary *line, NSDictionary *turn, double ms) {
    NSNumber *steps = [turn[@"instructions"] isKindOfClass:NSNumber.class] ? turn[@"instructions"] : nil;
    if (!steps) return;
    line[@"instructions"] = steps;
    if (ms > 0) line[@"stepsPerMs"] = @(lround(steps.doubleValue / ms));
}

/// One line for each touch turn: {"bubblepopTouch":phase,"x":..,"y":..,"ms":turn time,
/// "keys":[top-level keys of the reply], and the reply's fields that say what the input did:
/// error, inputError, errors, logs, clickDefault, clickHref, changed, nextWake, layouts (layouts
/// that the turn made); instructions and
/// stepsPerMs, the BubblePopJS steps of the turn and their rate}. The reply has
/// no field for user activation or for the events dispatched (WebScripts.turnAnswerOf).
- (void)reportTouch:(NSDictionary *)touch turn:(NSDictionary *)turn ms:(double)ms {
    NSMutableDictionary *line = [@{@"bubblepopTouch": touch[@"phase"], @"x": touch[@"x"], @"y": touch[@"y"],
        @"timestamp": touch[@"timestamp"], @"ms": @(round(ms * 10.0) / 10.0)} mutableCopy];
    if ([touch[@"scripted"] boolValue]) line[@"scripted"] = @YES;
    if (!turn) {
        line[@"reply"] = @"none";
    } else {
        line[@"keys"] = [turn.allKeys sortedArrayUsingSelector:@selector(compare:)];
        for (NSString *key in @[@"error", @"inputError", @"errors", @"logs", @"clickDefault",
                                @"clickHref", @"changed", @"nextWake", @"layouts"])
            if (turn[key]) line[key] = turn[key];
        addRate(line, turn, ms);
    }
    NSString *text = jsonString(line);
    fprintf(stderr, "%s\n", text ? text.UTF8String : "{\"bubblepopTouch\":\"unencodable\"}");
}

/// An integer without sign of at most 7 ASCII digits, at most `limit`; -1 otherwise.
static long long tapsNumber(NSString *text, long long limit) {
    if (text.length == 0 || text.length > 7) return -1;
    long long value = 0;
    for (NSUInteger i = 0; i < text.length; i++) {
        unichar c = [text characterAtIndex:i];
        if (c < '0' || c > '9') return -1;
        value = value * 10 + (c - '0');
    }
    return value <= limit ? value : -1;
}

/// "X,Y" as two coordinates; NO when it is not that.
static BOOL tapsPoint(NSString *text, long long *x, long long *y) {
    NSArray<NSString *> *parts = [text componentsSeparatedByString:@","];
    if (parts.count != 2) return NO;
    *x = tapsNumber(parts[0], kTapsMaxCoord);
    *y = tapsNumber(parts[1], kTapsMaxCoord);
    return *x >= 0 && *y >= 0;
}

static NSDictionary *tapsEvent(long long ms, NSString *phase, long long x, long long y) {
    return @{@"ms": @(ms), @"phase": phase, @"x": @(x), @"y": @(y)};
}

/// The events of a kTapsKey text, sorted by time (equal times keep the order of the text), or nil
/// with *error set and *taps, *drags undefined. The grammar of tools/ios/touch_script.py.
static NSArray<NSDictionary *> *parseTouchScript(NSString *spec, NSString **error, long *taps,
                                                 long *drags) {
    NSArray<NSString *> *items = [spec componentsSeparatedByString:@";"];
    if (items.count > kTapsMaxItems) { *error = @"more than 64 items"; return nil; }
    NSMutableArray<NSDictionary *> *events = [NSMutableArray array];
    *taps = 0; *drags = 0;
    NSCharacterSet *space = NSCharacterSet.whitespaceCharacterSet;
    for (NSUInteger index = 0; index < items.count; index++) {
        NSString *item = [items[index] stringByTrimmingCharactersInSet:space];
        NSArray<NSString *> *at = [item componentsSeparatedByString:@"@"];
        NSString *why = nil;
        if (item.length == 0) why = @"empty item";
        else if (at.count != 2) why = @"no single '@'";
        else if ([at[0] containsString:@">"]) {
            NSArray<NSString *> *ends = [at[0] componentsSeparatedByString:@">"];
            NSArray<NSString *> *when = [at[1] componentsSeparatedByString:@"+"];
            long long x1, y1, x2, y2;
            long long ms = when.count == 2 ? tapsNumber(when[0], kTapsMaxAtMs) : -1;
            long long dur = when.count == 2 ? tapsNumber(when[1], kTapsMaxDragMs) : -1;
            if (ends.count != 2 || when.count != 2) why = @"a drag is X1,Y1>X2,Y2@MS+DUR";
            else if (!tapsPoint(ends[0], &x1, &y1) || !tapsPoint(ends[1], &x2, &y2)) why = @"a point is not X,Y";
            else if (ms < 0 || dur < 0) why = @"MS or DUR is not an integer without sign under its limit";
            else if (dur == 0) why = @"DUR is 0";
            else {
                [events addObject:tapsEvent(ms, @"down", x1, y1)];
                for (long long t = kMoveMs; t < dur; t += kMoveMs)
                    [events addObject:tapsEvent(ms + t, @"move",
                        x1 + (long long)floor((double)(x2 - x1) * (double)t / (double)dur),
                        y1 + (long long)floor((double)(y2 - y1) * (double)t / (double)dur))];
                [events addObject:tapsEvent(ms + dur, @"up", x2, y2)];
                (*drags)++;
            }
        } else {
            long long x, y;
            long long ms = [at[1] containsString:@"+"] ? -2 : tapsNumber(at[1], kTapsMaxAtMs);
            if (ms == -2) why = @"a tap is X,Y@MS";
            else if (!tapsPoint(at[0], &x, &y)) why = @"a point is not X,Y";
            else if (ms < 0) why = @"MS is not an integer without sign under its limit";
            else {
                [events addObject:tapsEvent(ms, @"down", x, y)];
                [events addObject:tapsEvent(ms + kTapMs, @"up", x, y)];
                (*taps)++;
            }
        }
        if (why) {
            *error = [NSString stringWithFormat:@"item %lu (%@): %@", (unsigned long)(index + 1), item, why];
            return nil;
        }
    }
    // A stable sort by time: NSSortStable keeps the order of the text for equal times.
    return [events sortedArrayWithOptions:NSSortStable usingComparator:^NSComparisonResult(id a, id b) {
        return [a[@"ms"] compare:b[@"ms"]];
    }];
}

/// Reads kTapsKey from the launch arguments only. A refused text gives one console line and no
/// event; an accepted one gives the start line {"bubblepopTaps":{"taps","drags","events","lastMs"}}.
/// Reads kTraceKey and kSnapshotAtKey from the launch arguments. A refused snapshot list prints
/// {"bubblepopSnapshotAt":{"refused":..}} and keeps the default picture.
- (void)readTraceOptions {
    NSDictionary *args = [NSUserDefaults.standardUserDefaults volatileDomainForName:NSArgumentDomain];
    id trace = args[kTraceKey];
    _trace = [trace respondsToSelector:@selector(integerValue)] && [trace integerValue] == 1;
    id owners = args[kMemoryOwnersKey];
    _memoryOwners = [owners respondsToSelector:@selector(integerValue)] && [owners integerValue] == 1;
    id threadCpu = args[kThreadCpuKey];
    _threadCpu = [threadCpu respondsToSelector:@selector(integerValue)] && [threadCpu integerValue] == 1;
    if (_threadCpu) {
        // The first walk sets the totals, so the first record has the increase of its period only.
        _threadCpuLast = [NSMutableDictionary dictionary];
        BubblePopThreadCpu(_threadCpuLast, 0);
    }
    if (_trace) fprintf(stderr, "{\"bubblepopTrace\":{\"on\":true}}\n");
    // The async host's frame loop writes the same records (issue 1553); before, only the
    // main-thread loop below wrote them.
    if (_trace && _host) bpk_view_set_trace(_host, 1);
    // -BubblePopStartPage offline (tools/ios/phone.sh run --start rex): the browser opens Particle
    // Rex after its first frame (issue 1553: the measured runs could start only on the bundled
    // ident page or the new tab page). The engine routes the address; the host only names it.
    NSString *startPage = [NSUserDefaults.standardUserDefaults stringForKey:@"BubblePopStartPage"];
    if ([startPage isEqualToString:@"offline"] && _host) bpk_view_set_start_page(_host, "offline");
    _snapshotTimes = @[@(kBubblePopSnapshotDefaultMs)];
    id spec = args[kSnapshotAtKey];
    if (!spec) return;
    NSString *error = nil;
    NSArray<NSNumber *> *times = [spec isKindOfClass:NSString.class] ? BubblePopSnapshotTimes(spec, &error)
        : ([spec isKindOfClass:NSNumber.class] ? BubblePopSnapshotTimes([spec stringValue], &error) : nil);
    NSString *line = jsonString(times
        ? @{@"bubblepopSnapshotAt": @{@"times": times}}
        : @{@"bubblepopSnapshotAt": @{@"refused": error ?: @"not a text", @"defaultMs": @(kBubblePopSnapshotDefaultMs)}});
    if (line) fprintf(stderr, "%s\n", line.UTF8String);
    if (times) {
        _snapshotTimes = times;
        _snapshotNamed = YES;
    }
}

- (void)readTouchScript {
    id spec = [[NSUserDefaults.standardUserDefaults volatileDomainForName:NSArgumentDomain] objectForKey:kTapsKey];
    if (!spec) return;
    NSString *error = nil;
    long taps = 0, drags = 0;
    NSArray *events = [spec isKindOfClass:NSString.class]
        ? parseTouchScript(spec, &error, &taps, &drags) : nil;
    if (!events) {
        NSString *line = jsonString(@{@"bubblepopTaps": @{@"refused": error ?: @"not a text",
            @"spec": [spec isKindOfClass:NSString.class] ? spec : @""}});
        fprintf(stderr, "%s\n", line ? line.UTF8String : "{\"bubblepopTaps\":{\"refused\":\"unencodable\"}}");
        fflush(stderr);
        return;
    }
    _touchScript = events;
    NSString *line = jsonString(@{@"bubblepopTaps": @{@"taps": @(taps), @"drags": @(drags),
        @"events": @(events.count), @"lastMs": events.lastObject[@"ms"] ?: @0}});
    if (line) fprintf(stderr, "%s\n", line.UTF8String);
    fflush(stderr);
}

/// Schedules the events of kTapsKey after the initial document startup decision.
- (void)scheduleTouchScript {
    if (!_touchScript) return;
    NSArray<NSDictionary *> *events = _touchScript;
    _touchScript = nil;
    __weak BubblePopView *weakSelf = self;
    for (NSDictionary *e in events) {
        dispatch_time_t when = dispatch_time(DISPATCH_TIME_NOW, (int64_t)([e[@"ms"] longLongValue] * NSEC_PER_MSEC));
        dispatch_after(when, dispatch_get_main_queue(), ^{ [weakSelf scriptedTouch:e]; });
    }
}

/// One event of kTapsKey, sent as touchesBegan/Moved/Ended send a touch.
- (void)scriptedTouch:(NSDictionary *)e {
    NSString *phase = e[@"phase"];
    BubblePopTouchKind kind = [phase isEqualToString:@"down"] ? BubblePopTouchDown
        : [phase isEqualToString:@"up"] ? BubblePopTouchUp : BubblePopTouchMove;
    CGPoint at = CGPointMake([e[@"x"] doubleValue], [e[@"y"] doubleValue]);
    CFTimeInterval now = CACurrentMediaTime();
    if ([self asyncLoop] && _async && [self scriptedPan:kind at:at now:now]) return;
    [self pointer:kind at:at timestamp:now scripted:YES];
}

/// A scripted drag in the async host does what UIKit does for a finger (issue 1553): the page
/// pan recognizer takes the drag at the first move, the page's touch is cancelled, and the moves
/// and the end go to bpk_async_pan (the scroll and the fling). Before, scripted drags reached
/// only the page's touch path, so the page did not scroll and no frame was presented. Answers
/// YES when the event went to the pan.
- (BOOL)scriptedPan:(BubblePopTouchKind)kind at:(CGPoint)at now:(CFTimeInterval)now {
    if (kind == BubblePopTouchDown) {
        _scriptPanning = NO;
        _scriptPanAt = at;
        _scriptPanTime = now;
        _scriptPanVelocity = 0;
        return NO;
    }
    if (kind == BubblePopTouchMove) {
        if (!_scriptPanning) {
            _scriptPanning = YES;
            [self pointer:BubblePopTouchCancel at:at timestamp:now scripted:YES];
            bpk_async_pan(_async, 1, 0, 0, now);
        }
        double dy = at.y - _scriptPanAt.y;
        double dtMs = (now - _scriptPanTime) * 1000.0;
        if (dtMs > 0) _scriptPanVelocity = dy / dtMs;
        _scriptPanAt = at;
        _scriptPanTime = now;
        bpk_async_pan(_async, 2, dy, 0, now);
        [self wakeAsync];
        return YES;
    }
    if (kind == BubblePopTouchUp && _scriptPanning) {
        _scriptPanning = NO;
        bpk_async_pan(_async, 3, 0, _scriptPanVelocity, now);
        [self wakeAsync];
        return YES;
    }
    return NO;
}

/// The IPv4 address of the Wi-Fi interface (en0), or nil.
static NSString *wifiAddress(void) {
    struct ifaddrs *list = NULL;
    if (getifaddrs(&list) != 0) return nil;
    NSString *found = nil;
    for (struct ifaddrs *a = list; a && !found; a = a->ifa_next) {
        if (!a->ifa_addr || a->ifa_addr->sa_family != AF_INET || !(a->ifa_flags & IFF_UP)) continue;
        if (strcmp(a->ifa_name, "en0") != 0) continue;
        char text[INET_ADDRSTRLEN];
        const struct sockaddr_in *in = (const struct sockaddr_in *)a->ifa_addr;
        if (inet_ntop(AF_INET, &in->sin_addr, text, sizeof text)) found = @(text);
    }
    freeifaddrs(list);
    return found;
}

/// One console line on standard output, flushed (the WebDriver lines: the Mac reads them).
static void printLine(NSDictionary *fields) {
    NSString *line = jsonString(fields);
    printf("%s\n", line ? line.UTF8String : "{\"bubblepopWebDriver\":{\"refused\":\"unencodable\"}}");
    fflush(stdout);
}

/// Reads kWebDriverNetworkKey and kWebDriverPortKey from the launch arguments only. A port that
/// is not 1 to 65535 refuses the endpoint (one line); the client is checked by the Lean gate.
- (void)readWebDriver {
    NSDictionary *arguments = [NSUserDefaults.standardUserDefaults volatileDomainForName:NSArgumentDomain];
    id client = [arguments objectForKey:kWebDriverNetworkKey];
    if (!client) return;
    id port = [arguments objectForKey:kWebDriverPortKey];
    long value = kWebDriverDefaultPort;
    if (port) {
        value = [port isKindOfClass:NSString.class] ? tapsNumber(port, 65535) : -1;
        if (value < 1) {
            printLine(@{@"bubblepopWebDriver": @{@"refused": @"-BubblePopWebDriverPort is not 1 to 65535"}});
            return;
        }
    }
    if (![client isKindOfClass:NSString.class] || [client length] == 0) {
        printLine(@{@"bubblepopWebDriver": @{@"refused": @"-BubblePopDangerouslyEnableWebDriverOverNetwork needs the client address"}});
        return;
    }
    _webdriverClient = client;
    _webdriverPort = value;
}

/// Starts the endpoint after the script session starts (kWebDriverNetworkKey): the notice and the
/// warning, the gate and the listener (bpk_view_webdriver_start), then one line
/// {"bubblepopWebDriver":{"mode","address","port","client","secret"}} and a timer that answers
/// the requests every 50 ms (the display link stops when nothing changes).
- (void)startWebDriver {
    if (!_webdriverClient || !_scriptSession || _webdriverMode) return;
    NSString *client = _webdriverClient;
    _webdriverClient = nil;
    printf("%s\n", kReviewNotice);
    printLine(@{@"bubblepopWebDriver": @{@"warning": @"WebDriver endpoint on the network "
        "(Risk.webdriverEndpointNetwork): the secret and the page's answers go over Wi-Fi in clear "
        "text, and a device that can read the traffic can control the page while the endpoint is on. "
        "Use it only on a network where each device is trusted."}});
    NSString *address = wifiAddress();
    if (!address) {
        printLine(@{@"bubblepopWebDriver": @{@"refused": @"no IPv4 address on the Wi-Fi interface"}});
        return;
    }
    uint8_t buffer[1024];
    size_t length = bpk_view_webdriver_start(_host, _scriptSession.unsignedLongLongValue, address.UTF8String,
        (uint32_t)_webdriverPort, client.UTF8String, buffer, sizeof buffer);
    NSDictionary *answer = length > 0 && length <= sizeof buffer
        ? [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:buffer length:length] options:0 error:nil] : nil;
    if (![answer isKindOfClass:NSDictionary.class] || ![answer[@"ok"] boolValue]) {
        id why = [answer isKindOfClass:NSDictionary.class] ? answer[@"error"] : nil;
        printLine(@{@"bubblepopWebDriver": @{@"refused": why ?: @"no answer from the view host"}});
        return;
    }
    _webdriverMode = answer[@"mode"];
    printLine(@{@"bubblepopWebDriver": @{@"mode": _webdriverMode ?: @"", @"address": answer[@"address"] ?: @"",
        @"port": answer[@"port"] ?: @0, @"client": client, @"secret": answer[@"secret"] ?: @""}});
    __weak BubblePopView *weakSelf = self;
    _webdriverTimer = [NSTimer timerWithTimeInterval:0.05 repeats:YES block:^(NSTimer *timer) {
        (void)timer;
        [weakSelf pollWebDriver];
    }];
    [NSRunLoop.mainRunLoop addTimer:_webdriverTimer forMode:NSRunLoopCommonModes];
}

/// Answers the requests that wait (bpk_view_webdriver_poll), then draws a frame when there were
/// some: a command may have changed the page.
- (void)pollWebDriver {
    if (!_host || !_webdriverMode) return;
    CGFloat scale = [self renderScale];
    uint32_t width = (uint32_t)ceil(self.bounds.size.width * scale);
    uint32_t height = (uint32_t)ceil(self.bounds.size.height * scale);
    if (bpk_view_webdriver_poll(_host, width, height) > 0) {
        _needsRender = YES;
        [self setNeedsLayout];
    }
}

/// Adds "webdriver" (the mode) and "webdriverServed" (requests answered from the engine since
/// start) to the record, while an endpoint runs.
- (void)addWebDriverTo:(NSMutableDictionary *)fields {
    if (!_webdriverMode) return;
    fields[@"webdriver"] = _webdriverMode;
    uint8_t buffer[512];
    size_t length = bpk_view_webdriver_stats(_host, buffer, sizeof buffer);
    NSDictionary *stats = length > 0 && length <= sizeof buffer
        ? [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:buffer length:length] options:0 error:nil] : nil;
    if ([stats isKindOfClass:NSDictionary.class] && stats[@"served"]) fields[@"webdriverServed"] = stats[@"served"];
}

- (void)touchesBegan:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    (void)event;
    if (_pointerTouch) return;
    UITouch *touch = touches.anyObject;
    if (!touch) return;
    // UIScrollView: a touch on a page that is in a fling stops the fling; it is not a tap.
    if (_flinging) {
        _flinging = NO;
        if (_host) bpk_view_fling_stop(_host);
        [self setScrollRate:NO];
        _flingStopTouch = touch;
        fprintf(stderr, "{\"bubblepopFling\":\"stoppedByTouch\"}\n");
        return;
    }
    _pointerTouch = touch;
    _touchTapCount = touch.tapCount;
    [self pointer:BubblePopTouchDown at:[touch locationInView:self] timestamp:touch.timestamp scripted:NO];
}

- (void)touchesMoved:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    (void)event;
    if (_flingStopTouch && [touches containsObject:_flingStopTouch]) return;
    UITouch *touch = _pointerTouch;
    if (!touch || ![touches containsObject:touch]) return;
    [self pointer:BubblePopTouchMove at:[touch locationInView:self] timestamp:touch.timestamp scripted:NO];
}

- (void)touchesEnded:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    (void)event;
    if (_flingStopTouch && [touches containsObject:_flingStopTouch]) {
        _flingStopTouch = nil;
        return;
    }
    UITouch *touch = _pointerTouch;
    if (!touch || ![touches containsObject:touch]) return;
    _pointerTouch = nil;
    _touchTapCount = touch.tapCount;
    [self pointer:BubblePopTouchUp at:[touch locationInView:self] timestamp:touch.timestamp scripted:NO];
}

- (void)touchesCancelled:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    (void)event;
    if (_flingStopTouch && [touches containsObject:_flingStopTouch]) {
        _flingStopTouch = nil;
        return;
    }
    UITouch *touch = _pointerTouch;
    if (!touch || ![touches containsObject:touch]) return;
    _pointerTouch = nil;
    [self pointer:BubblePopTouchCancel at:[touch locationInView:self] timestamp:touch.timestamp scripted:NO];
}

/// Browser mode only: a one-finger pan scrolls the page and a pinch sets the text zoom. A pan
/// recognizer cancels the touches it takes (touchesCancelled sends the pointer cancel to the
/// chrome and the page, as Safari does); a tap stays a tap. The app with its bundled page (browser
/// mode off) gets no recognizers: its touches go to the page as before.
- (void)installPageGestures:(BOOL)on {
    if (on && !_pagePan) {
        _pagePan = [[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(pagePan:)];
        _pagePan.maximumNumberOfTouches = 1;
        _pagePinch = [[UIPinchGestureRecognizer alloc] initWithTarget:self action:@selector(pagePinch:)];
        [self addGestureRecognizer:_pagePan];
        [self addGestureRecognizer:_pagePinch];
    } else if (!on && _pagePan) {
        [self removeGestureRecognizer:_pagePan];
        [self removeGestureRecognizer:_pagePinch];
        _pagePan = nil;
        _pagePinch = nil;
        _flinging = NO;
        if (_host) bpk_view_fling_stop(_host);
    }
}

- (uint32_t)gestureZoomUnit {
    return (uint32_t)lround([self renderScale] * 100.0);
}

/// Content movement of the finger (UIKit points, positive down) to the engine; a frame follows.
- (void)scrollPageBy:(double)dy {
    if (!_host || dy == 0) return;
    if (bpk_view_scroll_by(_host, dy, [self gestureZoomUnit])) {
        _needsRender = YES;
        [self setScrollRate:YES];
        [self setNeedsLayout];
    }
}

/// The display rate while a pan or fling runs (kScrollPreferredHz), and the animation rate
/// (_displayHz) after it.
- (void)setScrollRate:(BOOL)on {
    if (_scrollRate == on) return;
    _scrollRate = on;
    if (_displayLink) _displayLink.preferredFrameRateRange = [self frameRateRange];
}

- (CAFrameRateRange)frameRateRange {
    return _scrollRate ? CAFrameRateRangeMake(kScrollMinimumHz, kScrollPreferredHz, kScrollPreferredHz)
        : CAFrameRateRangeMake(kDisplayMinimumHz, kDisplayMaximumHz, (float)_displayHz);
}

- (void)pagePan:(UIPanGestureRecognizer *)pan {
    if ([self asyncLoop]) {
        [self asyncPan:pan];
        return;
    }
    if (pan.state == UIGestureRecognizerStateBegan) {
        // (a finger on the page ends a fling in the view host too)
        _flinging = NO;
        if (_host) bpk_view_scroll_phase(_host, 1);
    }
    if (pan.state == UIGestureRecognizerStateBegan || pan.state == UIGestureRecognizerStateChanged) {
        double dy = [pan translationInView:self].y;
        [pan setTranslation:CGPointZero inView:self];
        [self scrollPageBy:dy];
    } else if (pan.state == UIGestureRecognizerStateEnded) {
        // The fling: the engine decides from the recognizer's speed at release (points per ms)
        // whether it starts (not below its stop speed, not while pulled past an edge); steps are
        // timed from the last tick's target time.
        double velocity = [pan velocityInView:self].y / 1000.0;
        CFTimeInterval now = _tickTarget > 0 ? _tickTarget : CACurrentMediaTime();
        _flinging = _host && bpk_view_fling_start(_host, velocity, now) != 0;
        if (!_flinging) [self setScrollRate:NO];
        _needsRender = YES;
        [self setNeedsLayout];
    } else if (pan.state == UIGestureRecognizerStateCancelled || pan.state == UIGestureRecognizerStateFailed) {
        if (_host) bpk_view_scroll_phase(_host, 3);
        [self setScrollRate:NO];
    }
}

/// One step of the fling for the frame of a display link tick: the engine gives the movement up
/// to `target`, the tick's targetTimestamp (the time the frame is shown), and whether the fling
/// goes on (WebHistory.flingStep: a late tick counts at most 100 ms; at an edge the rest of the
/// fling goes into the rubber band). The view does no arithmetic on the motion.
- (void)stepFlingTo:(CFTimeInterval)target {
    if (!_flinging || !_host) return;
    uint32_t bits = bpk_view_fling_step(_host, target, [self gestureZoomUnit]);
    if (bits & kFlingMoved) {
        _needsRender = YES;
        [self setNeedsLayout];
    }
    if (!(bits & kFlingRunning)) {
        _flinging = NO;
        _needsRender = YES;
        [self setScrollRate:NO];
    }
}

/// A pinch (issue https://github.com/danbri/factoidal-core/issues/1568). While the fingers move,
/// the frame on the screen is scaled about the point between them (pinchChanged:), within the
/// limits that the engine gave. At the end the engine saves the site's text size (the step of
/// Safari's page zoom nearest to the size times the scale) and draws one frame at it; the scale
/// stays until that frame is presented, so the page does not jump back to the old size first.
- (void)pagePinch:(UIPinchGestureRecognizer *)pinch {
    UIGestureRecognizerState state = pinch.state;
    if (state == UIGestureRecognizerStateBegan) {
        if (_flinging) {
            _flinging = NO;
            if (_host && ![self asyncLoop]) bpk_view_fling_stop(_host);
        }
        [self pinchBegan:pinch];
    } else if (state == UIGestureRecognizerStateChanged) {
        [self pinchChanged:pinch];
    } else if (state == UIGestureRecognizerStateCancelled || state == UIGestureRecognizerStateFailed) {
        _pinchSettling = YES;
        [self pinchSettled:@"cancelled"];
    }
    if ([self asyncLoop]) {
        if (state == UIGestureRecognizerStateEnded && _async) {
            [self pinchEnded];
            _pinchPosted++;
            _pinchDoneSeen = NO;
            bpk_async_pinch(_async, _pinchScale, _pinchFocus.y);
        }
        [self wakeAsync];
        return;
    }
    if (state != UIGestureRecognizerStateEnded || !_host) return;
    [self pinchEnded];
    CGFloat scale = [self renderScale];
    uint32_t width = (uint32_t)ceil(self.bounds.size.width * scale);
    uint32_t height = (uint32_t)ceil(self.bounds.size.height * scale);
    int32_t changed = bpk_view_pinch(_host, _pinchScale, _pinchFocus.y, width, height, [self gestureZoomUnit]);
    fprintf(stderr, "{\"bubblepopPinch\":{\"scale\":%.3f,\"changed\":%d}}\n", _pinchScale, changed);
    if (changed == 1) {
        _pinchAwaitFrame = YES;
        _needsRender = YES;
        [self setNeedsLayout];
    } else {
        [self pinchSettled:@"unchanged"];
    }
}

- (void)pinchBegan:(UIPinchGestureRecognizer *)pinch {
    uint32_t lo = 500, hi = 3000;
    bpk_pinch_limits(&lo, &hi);
    _pinchMin = lo / 1000.0;
    _pinchMax = hi / 1000.0;
    _pinchScale = 1;
    _pinchFocus = [pinch locationInView:self];
    _pinchStart = _pinchLast = CACurrentMediaTime();
    _pinchUpdates = 0;
    _pinchMaxGapMs = 0;
    _pinchSettling = NO;
    _pinchAwaitFrame = NO;
    _pinchGestures++;
}

/// The scale of the gesture, within the engine's limits, about the focus of its start: a
/// transform of the view (Core Animation composes it on the GPU at the display rate).
- (void)pinchChanged:(UIPinchGestureRecognizer *)pinch {
    _pinchScale = MAX(_pinchMin, MIN(_pinchMax, pinch.scale));
    CGPoint c = CGPointMake(CGRectGetMidX(self.bounds), CGRectGetMidY(self.bounds));
    CGFloat dx = _pinchFocus.x - c.x, dy = _pinchFocus.y - c.y;
    CGAffineTransform t = CGAffineTransformMakeTranslation(dx, dy);
    t = CGAffineTransformScale(t, _pinchScale, _pinchScale);
    t = CGAffineTransformTranslate(t, -dx, -dy);
    [CATransaction begin];
    [CATransaction setDisableActions:YES];
    self.transform = t;
    [CATransaction commit];
    CFTimeInterval now = CACurrentMediaTime();
    double gap = (now - _pinchLast) * 1000.0;
    _pinchLast = now;
    _pinchUpdates++;
    if (_pinchUpdates > 1) _pinchMaxGapMs = MAX(_pinchMaxGapMs, gap);
    fprintf(stderr, "{\"bubblepopPinchUpdate\":{\"ms\":%.1f,\"gapMs\":%.1f,\"scale\":%.3f}}\n",
        (now - _pinchStart) * 1000.0, gap, _pinchScale);
}

- (void)pinchEnded {
    _pinchSettling = YES;
    _pinchEnd = CACurrentMediaTime();
    fprintf(stderr, "{\"bubblepopPinchEnd\":{\"gestureMs\":%.1f,\"updates\":%ld,\"maxGapMs\":%.1f,\"scale\":%.3f}}\n",
        (_pinchEnd - _pinchStart) * 1000.0, (long)_pinchUpdates, _pinchMaxGapMs, _pinchScale);
    fflush(stderr);
    // A frame that never comes (an engine error) does not keep the scale.
    __weak BubblePopView *weakSelf = self;
    uint64_t gesture = _pinchGestures;
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(3 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{
        BubblePopView *view = weakSelf;
        if (view && view->_pinchGestures == gesture) [view pinchSettled:@"timeout"];
    });
}

/// The engine's frame at the new size is on the screen, or none comes: the scale ends.
- (void)pinchSettled:(NSString *)why {
    if (!_pinchSettling) return;
    _pinchSettling = NO;
    _pinchAwaitFrame = NO;
    [CATransaction begin];
    [CATransaction setDisableActions:YES];
    self.transform = CGAffineTransformIdentity;
    [CATransaction commit];
    fprintf(stderr, "{\"bubblepopPinchSettle\":{\"ms\":%.1f,\"by\":\"%s\"}}\n",
        (CACurrentMediaTime() - _pinchEnd) * 1000.0, why.UTF8String);
    fflush(stderr);
}

/// The asynchronous host: the end of a pinch waits for the view host's result (bpk_pinch_done),
/// then, when the size changed, for a frame presented in a later tick than the one that saw it.
- (void)pinchAfterTick:(uint32_t)bits {
    if (!_pinchSettling || _pinchPosted == 0) return;
    if (_pinchDoneSeen) {
        if (bits & kAsyncPresented) [self pinchSettled:@"presented"];
        return;
    }
    uint64_t done = bpk_pinch_done();
    if ((done >> 1) < _pinchPosted) return;
    if (!(done & 1)) [self pinchSettled:@"unchanged"];
    else _pinchDoneSeen = YES;
}

- (void)startDocumentWidth:(uint32_t)width height:(uint32_t)height zoomUnit:(uint32_t)zoomUnit {
    _started = YES;
    if (self.bundledPageName && self.documentURL.length == 0)
        bpk_view_set_bundled_name(_host, self.bundledPageName.UTF8String);
    NSDictionary *start = takeJSONReply(bpk_view_document_start(_host, _document.UTF8String,
        self.documentURL.UTF8String, width, height, zoomUnit, kBubblePopStepsPerMs,
        self.permitAudioWithoutActivation), bpk_view_runtime_free);
    if (start[@"error"]) logRuntimeError(start[@"error"]);
    else if (start) [self installScriptStart:start viewTime:[self turnTimeMs]];
    // The engine may give the address field the focus when a document commits (about:blank).
    if (self.browserChrome) [self showKeyboard:bpk_view_address_focused(_host) != 0];
    [self scheduleTouchScript];
}

- (void)updateRuntimeViewportWidth:(uint32_t)width height:(uint32_t)height zoomUnit:(uint32_t)zoomUnit {
    if (_scriptSession || !bpk_view_needs_runtime_resize(_host, width, height, zoomUnit)) return;
    NSDictionary *start = takeJSONReply(bpk_view_resize_start(_host, _document.UTF8String,
        width, height, zoomUnit, self.permitAudioWithoutActivation), bpk_view_runtime_free);
    if (start[@"error"]) logRuntimeError(start[@"error"]);
    else if (start) [self installScriptStart:start viewTime:[self turnTimeMs]];
}

- (void)updatePresentationAt:(uint64_t)time width:(uint32_t)width height:(uint32_t)height
                   zoomUnit:(uint32_t)zoomUnit {
    uint64_t elapsed = BubblePopPageTimeMs(time, _scriptStartViewTimeMs, _scriptInitialClock);
    if (!_scriptSession || (_fullTurnSent && (!_scriptWake || elapsed < _scriptWake.unsignedLongLongValue))) return;
    uint64_t advance = elapsed > _scriptClock ? elapsed - _scriptClock : 0;
    CFTimeInterval begin = CACurrentMediaTime();
    // `full` only for the first presentation turn: its answer carries all the page's commands.
    // Later answers carry them only when the page changed (`changed: true`); with `full` on every
    // turn each answer carried them and replaced _commands, so every turn looked like a change.
    BOOL full = !_fullTurnSent;
    NSDictionary *turn = takeJSONReply(bpk_view_script_presentation(_host, advance, full, width, height,
        zoomUnit), web_render_free);
    double ms = (CACurrentMediaTime() - begin) * 1000.0;
    if (ms > kSlowTurnMs) {
        NSMutableDictionary *line = [@{@"bubblepopTurn": @"presentation",
            @"ms": @(round(ms * 10.0) / 10.0)} mutableCopy];
        addRate(line, turn, ms);
        // The engine's phase fields say where a slow turn went: `ns` is the engine's own time
        // (ms minus ns is host time); layouts, layoutWhy and partStyles name a layout after a
        // document change, the cost of the slow start turns on Linux (2026-12-04, gpu.rs turn log).
        for (NSString *key in @[@"error", @"errors", @"clock", @"nextWake", @"ns", @"layouts",
                                @"layoutWhy", @"wholeStyles", @"wholeWhy", @"partStyles", @"tasks",
                                @"timers", @"jobs", @"reads", @"readOps", @"frames"])
            if (turn[key]) line[key] = turn[key];
        NSString *text = jsonString(line);
        if (text) fprintf(stderr, "%s\n", text.UTF8String);
    }
    _statTurns++;
    if (_trace) {
        NSString *line = jsonString(@{@"type": @"native-html-script", @"cause": @"presentation",
            @"t": @(round((CACurrentMediaTime() - _wallStart) * 100000.0) / 100.0),
            @"leanMs": @(round(ms * 100.0) / 100.0), @"advanceMs": @(advance)});
        if (line) fprintf(stderr, "%s\n", line.UTF8String);
    }
    if (turn) {
        _fullTurnSent = YES;
        _turnThisTick = YES;
        [self takeTurn:turn full:full];
        if (!(_frameOrigin > 0)) BubblePopStartupMark(kStartupFirstTurnDone);
    }
}

/// The replies of the page's script requests go to the engine in a `net` turn (the desktop's
/// ScriptWake::turn); the requests run on threads of the view host, off the main thread.
- (void)updateScriptNetworkAt:(uint64_t)time width:(uint32_t)width height:(uint32_t)height
                    zoomUnit:(uint32_t)zoomUnit {
    uint8_t pending = 0;
    if (!_scriptSession) {
        _scriptNetworkPending = NO;
        return;
    }
    uint64_t elapsed = BubblePopPageTimeMs(time, _scriptStartViewTimeMs, _scriptInitialClock);
    uint64_t advance = elapsed > _scriptClock ? elapsed - _scriptClock : 0;
    id turn = takeJSONReply(bpk_view_script_network(_host, advance, width, height, zoomUnit, &pending),
        bpk_view_runtime_free);
    _scriptNetworkPending = pending != 0;
    if (![turn isKindOfClass:NSDictionary.class]) return;
    if (turn[@"error"]) {
        logRuntimeError(turn[@"error"]);
        return;
    }
    _turnThisTick = YES;
    [self takeTurn:turn full:NO];
}

/// Reads the launch argument kAnimationScaleKey: 0 (rule off), 1, 2 or 3; absent or another value:
/// kDefaultAnimationScaleWithLayers with layers (readLayers runs first), else
/// kDefaultAnimationScale. Sets _animationZoomUnit.
- (void)readAnimationScale {
    id value = [NSUserDefaults.standardUserDefaults objectForKey:kAnimationScaleKey];
    NSInteger fallback = _layers ? kDefaultAnimationScaleWithLayers : kDefaultAnimationScale;
    NSInteger requested = value ? [NSUserDefaults.standardUserDefaults integerForKey:kAnimationScaleKey]
                                : fallback;
    BOOL valid = requested >= 0 && requested <= 3;
    NSInteger used = valid ? requested : fallback;
    _animationZoomUnit = (uint32_t)(used * 100);
    if (!_reportedAnimationScale) {
        _reportedAnimationScale = YES;
        fprintf(stderr, "{\"bubblepopAnimationScale\":{\"requested\":%ld,\"used\":%ld%s%s}}\n",
            (long)requested, (long)used, valid ? "" : ",\"ignored\":true",
            value ? "" : (_layers ? ",\"why\":\"default with layers: full resolution\"" : ",\"why\":\"default\""));
    }
}

/// Reads the launch argument kDisplayHzKey (BubblePopDisplayHzUsed in BubblePopDisplay.h) and sets
/// _displayHz. One console line: the requested and used rate, with "refused":true when the value is
/// not 60, 80, 90 or 120 (then the default is used).
- (void)readDisplayHz {
    id value = [NSUserDefaults.standardUserDefaults objectForKey:kDisplayHzKey];
    long requested = value ? (long)[NSUserDefaults.standardUserDefaults integerForKey:kDisplayHzKey] : 0;
    int refused = 0;
    _displayHz = BubblePopDisplayHzUsed(requested, value != nil, &refused);
    fprintf(stderr, "{\"bubblepopDisplayHz\":{\"requested\":%ld,\"used\":%d%s}}\n",
        requested, _displayHz, refused ? ",\"refused\":true,\"allowed\":[60,80,90,120]" : "");
}

/// Reads the launch argument kFrameTimeKey (BubblePopFrameTimeMode in BubblePopFrameTime.h) and
/// sets _frameTimeMode. One console line: the requested and used rule.
- (void)readFrameTime {
    id value = [NSUserDefaults.standardUserDefaults objectForKey:kFrameTimeKey];
    NSString *text = [value isKindOfClass:NSString.class] ? value : (value ? [value description] : nil);
    int refused = 0;
    _frameTimeMode = BubblePopFrameTimeMode(text.UTF8String, &refused);
    NSMutableDictionary *line = [@{@"requested": text ?: @"",
        @"used": @(BubblePopFrameTimeName(_frameTimeMode))} mutableCopy];
    if (refused) { line[@"refused"] = @YES; line[@"allowed"] = @[@"target", @"callback"]; }
    NSString *text2 = jsonString(@{@"bubblepopFrameTime": line});
    if (text2) fprintf(stderr, "%s\n", text2.UTF8String);
}

/// Elapsed ms from the one origin to now, by the callback rule (truncated): the time of script
/// turns and of the GPU loop start in both modes. Never goes back.
- (uint64_t)turnTimeMs {
    _lastTurnTimeMs = BubblePopFrameTimeMs(kBubblePopFrameTimeCallback, _frameOrigin,
        CACurrentMediaTime(), 0, _lastTurnTimeMs);
    return _lastTurnTimeMs;
}

/// The animation time of this frame by _frameTimeMode (BubblePopFrameTimeMs): the last tick's
/// targetTimestamp (target) or now (callback), as elapsed ms from the one origin.
- (uint64_t)frameTimeMs {
    _lastFrameTimeMs = BubblePopFrameTimeMs(_frameTimeMode, _frameOrigin, CACurrentMediaTime(),
        _tickTarget, _lastFrameTimeMs);
    return _lastFrameTimeMs;
}

/// Prints the start line once (BubblePopStartup.h), with the process start from the kernel.
- (void)printStartLine {
    if (_startPrinted) return;
    _startPrinted = YES;
    if (!(BubblePopStartupMarks[kStartupProcess] > 0))
        BubblePopStartupMarks[kStartupProcess] = processStartMedia();
    char line[1536];
    int n = BubblePopStartupLine(BubblePopStartupMarks, _haveStartSplit ? _startSplit : NULL, line, sizeof line);
    if (n > 0 && (size_t)n < sizeof line) fprintf(stderr, "%s\n", line);
}

/// The launch argument BubblePopRenderScale when it is 1, 2 or 3 (a fixed test scale), else 0.
- (CGFloat)fixedScale {
    double requested = [NSUserDefaults.standardUserDefaults doubleForKey:kRenderScaleKey];
    return (requested == 1 || requested == 2 || requested == 3) ? (CGFloat)requested : 0;
}

/// True when the render requests carry the scale rule: kAnimationScaleKey is not 0 and no fixed
/// scale is set.
- (BOOL)animationScaleRule {
    return _animationZoomUnit != 0 && [self fixedScale] == 0;
}

/// The scale of the drawable in pixels per point, in this order: the launch argument
/// BubblePopRenderScale when it is 1, 2 or 3 (a fixed test scale); else, while the scale rule is on
/// (animationScaleRule), the last render reply's nextZoomUnit / 100; else the screen's nativeScale.
/// The first call with a window prints one line
/// {"bubblepopRenderScale":{"requested":r,"screen":s,"used":u}} (with "ignored":true when the
/// argument has another value than 0, 1, 2 or 3).
- (CGFloat)renderScale {
    CGFloat screen = self.window.screen.nativeScale;
    double requested = [NSUserDefaults.standardUserDefaults doubleForKey:kRenderScaleKey];
    CGFloat fixed = [self fixedScale];
    CGFloat used = fixed != 0 ? fixed
        : ([self animationScaleRule] && _nextZoomUnit != 0 ? (CGFloat)_nextZoomUnit / 100.0 : screen);
    if (!_reportedScale && self.window) {
        _reportedScale = YES;
        fprintf(stderr, "{\"bubblepopRenderScale\":{\"requested\":%.2f,\"screen\":%.2f,\"used\":%.2f%s}}\n",
            requested, screen, used, (fixed == 0 && requested != 0) ? ",\"ignored\":true" : "");
    }
    return used;
}

- (void)drawFrame {
    CGSize bounds = self.bounds.size;
    if (!_host || !self.window || bounds.width < 1 || bounds.height < 1) return;
    BubblePopStartupMark(kStartupFirstDraw);
    CGFloat scale = [self renderScale];
    _lastScale = scale;
    self.contentScaleFactor = scale;
    CAMetalLayer *metal = (CAMetalLayer *)self.layer;
    metal.contentsScale = scale;
    uint32_t width = (uint32_t)ceil(bounds.width * scale);
    uint32_t height = (uint32_t)ceil(bounds.height * scale);
    uint32_t zoomUnit = (uint32_t)lround(scale * 100.0);
    [self startGpuLoopIfDueAt:[self turnTimeMs]];
    if (_gpuLoop) {
        // The drawable keeps the size of the last scene: the surface is configured for it.
        [self drawGpuLoopFrameWidth:_lastWidth height:_lastHeight];
        return;
    }
    if (!_reportedView) {
        _reportedView = YES;
        UIEdgeInsets w = self.window.safeAreaInsets;
        CGRect f = [self convertRect:self.bounds toView:nil];
        fprintf(stderr, "{\"bubblepopView\":{\"x\":%.1f,\"y\":%.1f,\"width\":%.1f,\"height\":%.1f,"
            "\"window\":[%.1f,%.1f],\"safeArea\":{\"top\":%.1f,\"left\":%.1f,\"bottom\":%.1f,\"right\":%.1f},"
            "\"scale\":%.2f,\"userInteraction\":%d}}\n",
            f.origin.x, f.origin.y, f.size.width, f.size.height,
            self.window.bounds.size.width, self.window.bounds.size.height,
            w.top, w.left, w.bottom, w.right, scale, self.userInteractionEnabled);
    }
    if (!_reportedFrameLatency) {
        _reportedFrameLatency = YES;
        fprintf(stderr, "{\"bubblepopFrameLatency\":{\"requested\":%ld,\"used\":%u}}\n",
            (long)_frameLatencyRequested, bpk_view_frame_latency(_host));
    }
    metal.drawableSize = CGSizeMake(width, height);
    _turnThisTick = NO;
    // Script turns: the callback rule. The frame (animationTime, timelineMs): _frameTimeMode.
    // Both are read before the turn: in callback mode they are equal, the rule up to build 13; in
    // target mode a long turn does not change the frame time.
    uint64_t turnTime = [self turnTimeMs];
    uint64_t time = [self frameTimeMs];
    CFTimeInterval frameStart = CACurrentMediaTime();
    if (_started) [self updateRuntimeViewportWidth:width height:height zoomUnit:zoomUnit];
    else [self startDocumentWidth:width height:height zoomUnit:zoomUnit];
    [self updatePresentationAt:turnTime width:width height:height zoomUnit:zoomUnit];
    [self updateScriptNetworkAt:turnTime width:width height:height zoomUnit:zoomUnit];
    CFTimeInterval presented = CACurrentMediaTime();
    // No work when nothing changes: the last render call presented its frame and said that nothing
    // animates natively, and no turn, touch, layout or size change has come since. The tick makes
    // no engine call and no GPU submit.
    if (!_needsRender && !_turnThisTick && _lastRenderOK && !_lastNativeAnimation &&
        _lastWidth == width && _lastHeight == height &&
        _lastAnimated == _animated && _lastCommands == _commands) {
        _statSkipped++;
        [self flushRecordAt:presented width:width height:height];
        return;
    }
    // layoutSections: the boxes, glyph runs and links come as two binary sections, not as decimal
    // text that this host does not read (issue 1395: 1,345 M of 2,795 M instructions of a layout
    // render of long-text.html). The fixed fields here, in tools/ios/replay-frame-loop.py and in
    // tools/frame_budget_lib.py are the same: tools/ios/test_render_request.py.
    NSMutableDictionary *request = [@{@"cpu": @NO, @"nativeAnimation": @YES, @"layoutSections": @YES,
        @"animationTime": @(time), @"checks": @NO, @"zoomUnit": @(zoomUnit)} mutableCopy];
    if (_animated) request[@"animated"] = _animated;
    if (_commands) request[@"commands"] = _commands;
    if (_frameStats) request[@"stats"] = @YES;
    // The scale rule: the engine answers nextZoomUnit, the scale of the next frame.
    BOOL scaleRule = [self animationScaleRule];
    if (scaleRule) {
        request[@"screenZoomUnit"] = @((uint32_t)lround(self.window.screen.nativeScale * 100.0));
        request[@"animationZoomUnit"] = @(_animationZoomUnit);
    }
    // The script clock of this frame: the engine computes the values of CSS animations of
    // transform and opacity at this time itself, with no presentation turn
    // (docs/designissues/2026-12-03-css-compositor.md).
    uint64_t pageClock = BubblePopPageTimeMs(time, _scriptStartViewTimeMs, _scriptInitialClock);
    if (_scriptSession) request[@"timelineMs"] = @(pageClock);
    NSString *encoded = jsonString(request);
    if (!encoded) return;
    [self sendDeviceState];
    uint8_t nativeAnimation = 0;
    CFTimeInterval renderStart = CACurrentMediaTime();
    BubblePopStartupMark(kStartupRenderCall);
    int32_t result = bpk_view_render(_host, (__bridge void *)metal, _document.UTF8String,
        encoded.UTF8String, width, height, scale, &nativeAnimation);
    double renderMs = (CACurrentMediaTime() - renderStart) * 1000.0;
    // 1: presented. 2: compositeSame, no submit, the shown image stays (a render call that shows
    // no new frame: it is not in the frame times; the record counts it as compositeSameFrames).
    BOOL shown = result == 1;
    BOOL firstShown = shown && !(_frameOrigin > 0);
    BOOL rendered = result == 1 || result == 2;
    if (_layers) [self countLayers];
    if (result == 2) {
        [self flushRecordAt:CACurrentMediaTime() width:width height:height];
    } else {
        [self recordFrameFrom:frameStart presented:presented width:width height:height];
    }
    if (rendered) _reportedRenderError = nil;
    if (shown && !(BubblePopStartupMarks[kStartupSubmitted] > 0)) {
        BubblePopStartupMark(kStartupSubmitted);
        double split[kSplitValues] = {0};
        uint32_t written = bpk_view_timing(_host, split, kSplitValues);
        for (int i = 0; i < kStartupSplit; i++) _startSplit[i] = (uint32_t)i < written ? split[i] : 0;
        _haveStartSplit = written >= kStartupSplit;
    }
    if (shown) {
        bpk_view_presented(_host);
        if (_pinchAwaitFrame) [self pinchSettled:@"presented"];
        // The one origin of all host times, taken once (BubblePopFrameTime.h).
        if (!(_frameOrigin > 0)) _frameOrigin = CACurrentMediaTime();
        // The step of the animation time from the last frame that the engine made.
        if (_haveMadeTime) {
            uint64_t step = time - _lastMadeTimeMs;
            if (_statSteps == 0 || step < _statStepMin) _statStepMin = step;
            if (_statSteps == 0 || step > _statStepMax) _statStepMax = step;
            _statSteps++;
        }
        _lastMadeTimeMs = time;
        _haveMadeTime = YES;
    }
    if (_trace) {
        CFTimeInterval end = CACurrentMediaTime();
        NSString *line = jsonString(BubblePopFrameTraceRecord((end - _wallStart) * 1000.0, _traceFrame++,
            (end - frameStart) * 1000.0, renderMs, (presented - frameStart) * 1000.0,
            _scriptSession ? pageClock : 0, result, scale));
        if (line) fprintf(stderr, "%s\n", line.UTF8String);
    }
    // A temporarily unavailable drawable keeps a pending frame until a display-link tick can
    // present it. A permanent render error does not create a retry loop.
    BOOL retryDrawable = result == 0;
    _needsRender = retryDrawable;
    _lastRenderOK = rendered;
    _lastNativeAnimation = nativeAnimation;
    _lastWidth = width;
    _lastHeight = height;
    _lastAnimated = _animated;
    _lastCommands = _commands;
    if (_frameStats && rendered) [self countFrameClass];
    // A reply with no nextZoomUnit (a failed frame, or the rule off) keeps the last one.
    uint32_t nextZoom = scaleRule ? bpk_view_next_zoom_unit(_host) : 0;
    if (nextZoom != 0) _nextZoomUnit = nextZoom;
    // The engine asks for another zoom unit (an animation started, or ended): one more frame at
    // that scale, even when nothing animates. That frame has another drawable size, so the rule
    // "no work when nothing changes" above does not skip it; after it the loop stops as before.
    BOOL rescale = scaleRule && _nextZoomUnit != 0 && _nextZoomUnit != zoomUnit;
    if (_snapshotNext < _snapshotTimes.count && time >= _snapshotTimes[_snapshotNext].unsignedLongLongValue) {
        // One picture for the earliest time due; later times already passed are skipped.
        uint64_t asked = _snapshotTimes[_snapshotNext].unsignedLongLongValue;
        while (_snapshotNext < _snapshotTimes.count && time >= _snapshotTimes[_snapshotNext].unsignedLongLongValue)
            _snapshotNext++;
        [self writeSnapshotAsked:asked viewMs:time pageClock:(_scriptSession ? pageClock : 0) shown:shown];
    }
    if (shown) {
        _shownViewMs = time;
        _shownPageClockMs = _scriptSession ? pageClock : 0;
    }
    if (firstShown) [self submitTouch:nil width:width height:height zoomUnit:zoomUnit];
    // (a pull past an edge animates until the engine ends its return: bpk_view_pulled)
    if (_host && bpk_view_pulled(_host) && !_flinging &&
        _pagePan.state != UIGestureRecognizerStateBegan && _pagePan.state != UIGestureRecognizerStateChanged)
        _needsRender = YES;
    BOOL animating = _needsRender || _navigationLoading || _flinging || _scriptNetworkPending ||
        (rendered && (nativeAnimation || _scriptWake != nil || rescale));
    if (animating && !_displayLink) {
        [self endIdle];
        _displayLink = [CADisplayLink displayLinkWithTarget:self selector:@selector(displayFrame:)];
        _displayLink.preferredFrameRateRange = [self frameRateRange];
        _lastTickTimestamp = 0;
        [_displayLink addToRunLoop:NSRunLoop.mainRunLoop forMode:NSRunLoopCommonModes];
    } else if (!animating) {
        [_displayLink invalidate];
        _displayLink = nil;
        [self beginIdle];
    }
    // No display link runs after the first frame: print the start line now, with no presented mark.
    if (!_displayLink && BubblePopStartupMarks[kStartupSubmitted] > 0) [self printStartLine];
}

/// Reads bpk_view_layer_stats after a render call (kLayersKey) and keeps the largest op count of
/// one composite frame and the largest textureBytes of the record period. A count that went down
/// (the view host freed its compositor after a refused frame) starts again from 0.
- (void)countLayers {
    double now[kLayerStats];
    uint32_t written = bpk_view_layer_stats(_host, now, kLayerStats);
    if (written < kLayerStats) return;
    double frames = now[kLayerComposite] - _layerNow[kLayerComposite];
    double ops = now[kLayerOps] - _layerNow[kLayerOps];
    if (frames > 0 && ops >= 0 && ops / frames > _layerOpsMax) _layerOpsMax = ops / frames;
    if (now[kLayerTextureBytes] > _layerTexturePeak) _layerTexturePeak = now[kLayerTextureBytes];
    memcpy(_layerNow, now, sizeof now);
}

/// The difference of a layer count over the record period; the count itself when it went down.
static double layerDelta(const double *now, const double *base, int index) {
    return now[index] >= base[index] ? now[index] - base[index] : now[index];
}

/// The fallback reason counts of the view host, as a dictionary; empty when there are none.
- (NSDictionary<NSString *, NSNumber *> *)layerReasons {
    uint8_t buffer[2048];
    size_t length = bpk_view_layer_fallback_reasons(_host, buffer, sizeof buffer);
    if (length == 0 || length > sizeof buffer) return @{};
    id value = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:buffer length:length]
        options:0 error:nil];
    return [value isKindOfClass:NSDictionary.class] ? value : @{};
}

/// Adds the layer fields of the record period (contract 9.8), with kLayersKey only:
/// compositeFrames, compositeSameFrames, fallbackFrames, rastersMade, rasterPx, compositeErrors
/// (counts in the period); fallbackReasons (counts by reason in the period, only when there are
/// some); textureBytes (held at the end of the period) and textureBytesPeak; compositeOpsMean (ops
/// for each composite frame) and compositeOpsMax; gpuRasterMs and gpuCompositeMs (the last GPU
/// timer sample, -1 for none); texturesNew and poolReuses (counts in the period: raster
/// textures made new, and taken from the texture pool) and poolMb (held by the pool at the end).
- (void)addLayersTo:(NSMutableDictionary *)fields {
    if (!_layers) return;
    const double *now = _layerNow, *base = _layerBase;
    double frames = layerDelta(now, base, kLayerComposite);
    double ops = layerDelta(now, base, kLayerOps);
    fields[@"compositeFrames"] = @(frames);
    fields[@"compositeSameFrames"] = @(layerDelta(now, base, kLayerSame));
    fields[@"fallbackFrames"] = @(layerDelta(now, base, kLayerFallback));
    fields[@"rastersMade"] = @(layerDelta(now, base, kLayerRasters));
    fields[@"rasterPx"] = @(layerDelta(now, base, kLayerRasterPx));
    fields[@"compositeErrors"] = @(layerDelta(now, base, kLayerErrors));
    fields[@"textureBytes"] = @(now[kLayerTextureBytes]);
    fields[@"textureBytesPeak"] = @(MAX(_layerTexturePeak, now[kLayerTextureBytes]));
    fields[@"compositeOpsMean"] = @(frames > 0 ? round(ops / frames * 10.0) / 10.0 : 0);
    fields[@"compositeOpsMax"] = @(_layerOpsMax);
    fields[@"gpuRasterMs"] = @(round(now[kLayerGpuRaster] * 1000.0) / 1000.0);
    fields[@"gpuCompositeMs"] = @(round(now[kLayerGpuComposite] * 1000.0) / 1000.0);
    fields[@"texturesNew"] = @(layerDelta(now, base, kLayerTexturesCreated));
    fields[@"poolReuses"] = @(layerDelta(now, base, kLayerPoolReuses));
    fields[@"poolMb"] = @(round(now[kLayerPoolBytes] / 104857.6) / 10.0);
    NSDictionary<NSString *, NSNumber *> *reasons = [self layerReasons];
    NSMutableDictionary *changed = [NSMutableDictionary dictionary];
    for (NSString *reason in reasons) {
        long long count = reasons[reason].longLongValue - _layerReasonsBase[reason].longLongValue;
        if (count > 0) changed[reason] = @(count);
    }
    if (changed.count) fields[@"fallbackReasons"] = changed;
    NSDictionary *policy = [self layerPolicy];
    if (policy) {
        fields[@"compositePolicy"] = policy[@"policy"] ?: @"";
        fields[@"plainRedraws"] = @([policy[@"plainRedraws"] doubleValue] - _layerPlainBase);
        fields[@"forgotAll"] = @([policy[@"forgotAll"] doubleValue] - _layerForgotBase);
    }
}

/// bpk_view_layer_policy as a dictionary, nil when it does not decode.
- (NSDictionary *)layerPolicy {
    uint8_t buffer[512];
    size_t length = bpk_view_layer_policy(_host, buffer, sizeof buffer);
    if (length == 0 || length > sizeof buffer) return nil;
    id value = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:buffer length:length]
        options:0 error:nil];
    return [value isKindOfClass:NSDictionary.class] ? value : nil;
}

/// Adds the last render reply's frameClass to the counts of the record period (kFrameStatsKey).
- (void)countFrameClass {
    uint8_t buffer[1024];
    size_t length = bpk_view_frame_class(_host, buffer, sizeof buffer);
    if (length == 0 || length > sizeof buffer) return;
    id value = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:buffer length:length]
        options:NSJSONReadingFragmentsAllowed error:nil];
    if ([value isKindOfClass:NSString.class]) {
        _statFrameClass[value] = @(_statFrameClass[value].longLongValue + 1);
    } else if ([value isKindOfClass:NSDictionary.class]) {
        for (NSString *key in value)
            if ([value[key] isKindOfClass:NSNumber.class])
                _statFrameClass[key] = @(_statFrameClass[key].longLongValue + [value[key] longLongValue]);
    }
}

/// The record's sound fields. A page with no sound context gives none of them.
/// - audioState, audioContexts, audioFramesPlayed, audioUnderruns: only when the last turn answer's
///   audio field (WebScripts.audioJson; engines from main 52d916d9a on) has a context. audioState:
///   the state of the first context ("suspended", "running", "closed"); audioContexts: their
///   number; the other two: sums over the contexts of framesPlayed and underruns, as the rendering
///   side reported them.
/// - sinkRuns, sinkFramesRead, sinkUnderruns, sinkSilent: only when the engine op audioRuns gives at
///   least one run (a context that renders to the audio sink). The counters of the sink
///   (l4_sink_counters in formal/lean4/ffi/audio_sink.c), as each run's task last read them: runs,
///   and sums over the runs of read (frames the output took), underruns (under-run events) and
///   silent (frames of silence that the output played for want of data).
/// The sink counters have no peak level, so the record has none.
- (void)addSoundTo:(NSMutableDictionary *)fields width:(uint32_t)width height:(uint32_t)height {
    // A GPU loop record (kGpuLoopKey) makes no engine call.
    if (_gpuLoop) return;
    long long played = 0, under = 0;
    for (id item in _audio) {
        if (![item isKindOfClass:NSDictionary.class]) continue;
        if (!fields[@"audioState"] && [item[@"state"] isKindOfClass:NSString.class])
            fields[@"audioState"] = item[@"state"];
        if ([item[@"framesPlayed"] isKindOfClass:NSNumber.class]) played += [item[@"framesPlayed"] longLongValue];
        if ([item[@"underruns"] isKindOfClass:NSNumber.class]) under += [item[@"underruns"] longLongValue];
    }
    if (_audio.count > 0) {
        fields[@"audioContexts"] = @(_audio.count);
        fields[@"audioFramesPlayed"] = @(played);
        fields[@"audioUnderruns"] = @(under);
    }
    // No script session: no page, so no audio run (the op needs no page, but saves a call).
    if (!_scriptSession) return;
    NSDictionary *runs = [self query:@{@"op": @"audioRuns"} html:@"" width:width height:height];
    if (![runs[@"items"] isKindOfClass:NSArray.class] || [runs[@"items"] count] == 0) return;
    long long read = 0, sinkUnder = 0, silent = 0;
    for (id run in runs[@"items"]) {
        if (![run isKindOfClass:NSDictionary.class]) continue;
        if ([run[@"read"] isKindOfClass:NSNumber.class]) read += [run[@"read"] longLongValue];
        if ([run[@"underruns"] isKindOfClass:NSNumber.class]) sinkUnder += [run[@"underruns"] longLongValue];
        if ([run[@"silent"] isKindOfClass:NSNumber.class]) silent += [run[@"silent"] longLongValue];
    }
    fields[@"sinkRuns"] = @([runs[@"items"] count]);
    fields[@"sinkFramesRead"] = @(read);
    fields[@"sinkUnderruns"] = @(sinkUnder);
    fields[@"sinkSilent"] = @(silent);
    // The measures of the first run, as the engine gives them (engines from 4d85200dc on have
    // maxAsk, writerQos, keepAhead and window, the measures since the last audioRuns, that is, of
    // this record's second; https://github.com/danbri/factoidal-core/issues/1384).
    id first = [runs[@"items"] firstObject];
    if ([first isKindOfClass:NSDictionary.class]) {
        NSMutableDictionary *run = [NSMutableDictionary dictionary];
        for (NSString *key in @[@"quanta", @"renderNs", @"batches", @"batchNs", @"batchMaxNs",
                                @"batchMaxMsgs", @"aheadMin", @"aheadMax", @"looks", @"firstWriteNs",
                                @"firstSoundNs", @"plans", @"planMedianNs", @"planMaxNs", @"maxNodes",
                                @"maxEdges", @"maxAsk", @"writerQos", @"keepAhead", @"window"])
            if (first[key] != nil && first[key] != NSNull.null) run[key] = first[key];
        if (run.count) fields[@"sinkRun"] = run;
    }
}

static int compareDoubles(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return x < y ? -1 : x > y;
}

/// CPU time of the process (user plus system), in milliseconds.
static double processCpuMs(void) {
    struct rusage usage;
    if (getrusage(RUSAGE_SELF, &usage) != 0) return 0;
    return (double)(usage.ru_utime.tv_sec + usage.ru_stime.tv_sec) * 1000.0 +
        (double)(usage.ru_utime.tv_usec + usage.ru_stime.tv_usec) / 1000.0;
}

/// Memory and threads of the process, read once for each record (not for each frame):
/// footprintMb, the phys_footprint of task_info TASK_VM_INFO in MB (the number that iOS compares
/// with the app's memory limit); footprintPeakMb, ledger_phys_footprint_peak when the SDK's struct
/// has it and the kernel filled it (else no field); threads, the count from task_threads.
static void addMemory(NSMutableDictionary *fields) {
    task_vm_info_data_t info;
    mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
    if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&info, &count) == KERN_SUCCESS) {
        if (count >= TASK_VM_INFO_REV1_COUNT)
            fields[@"footprintMb"] = @(round((double)info.phys_footprint / 104857.6) / 10.0);
#ifdef TASK_VM_INFO_REV3_COUNT
        if (count >= TASK_VM_INFO_REV3_COUNT)
            fields[@"footprintPeakMb"] = @(round((double)info.ledger_phys_footprint_peak / 104857.6) / 10.0);
#endif
    }
    thread_act_array_t list = NULL;
    mach_msg_type_number_t threads = 0;
    if (task_threads(mach_task_self(), &list, &threads) == KERN_SUCCESS) {
        fields[@"threads"] = @(threads);
        for (mach_msg_type_number_t i = 0; i < threads; i++) mach_port_deallocate(mach_task_self(), list[i]);
        vm_deallocate(mach_task_self(), (vm_address_t)list, sizeof(thread_t) * threads);
    }
}

static const char *thermalName(void) {
    switch (NSProcessInfo.processInfo.thermalState) {
        case NSProcessInfoThermalStateNominal: return "nominal";
        case NSProcessInfoThermalStateFair: return "fair";
        case NSProcessInfoThermalStateSerious: return "serious";
        case NSProcessInfoThermalStateCritical: return "critical";
    }
    return "unknown";
}

/// Sorts `values` and gives the middle one; 0 when there is none.
static double median(double *values, int count) {
    if (count <= 0) return 0;
    qsort(values, (size_t)count, sizeof(double), compareDoubles);
    return values[count / 2];
}

/// Opens a record period at `now` when none is open.
- (void)beginPeriodIfNeededAt:(CFTimeInterval)now {
    if (_statStart != 0) return;
    _statStart = now;
    _statCpuStartMs = processCpuMs();
}

/// Clears the counters of the record period. The next tick or frame opens a new period.
- (void)resetPeriod {
    _statStart = 0;
    _statCount = 0;
    _statPresentMs = 0;
    _statRenderMs = 0;
    _statTicks = 0;
    _statRenders = 0;
    _statTurns = 0;
    _statSkipped = 0;
    for (int i = 0; i < kSplitStages; i++) _statSplitMs[i] = 0;
    _statTickCount = 0;
    _statSteps = 0;
    _statStepMin = 0;
    _statStepMax = 0;
    _statLateMax = 0;
    [_statFrameClass removeAllObjects];
    if (_layers) {
        memcpy(_layerBase, _layerNow, sizeof _layerBase);
        _layerOpsMax = 0;
        _layerTexturePeak = _layerNow[kLayerTextureBytes];
        _layerReasonsBase = [self layerReasons];
        NSDictionary *policy = [self layerPolicy];
        _layerPlainBase = [policy[@"plainRedraws"] doubleValue];
        _layerForgotBase = [policy[@"forgotAll"] doubleValue];
    }
}

/// Adds one render call to the record (its frame time, and the time split from bpk_view_timing),
/// then prints the record when its period is 1 s or longer. frameMs is the engine and GPU work of
/// drawFrame, from the presentation turn to the end of the render call; it does not include the
/// wait for the next display tick.
- (void)recordFrameFrom:(CFTimeInterval)start presented:(CFTimeInterval)presented
                  width:(uint32_t)width height:(uint32_t)height {
    CFTimeInterval end = CACurrentMediaTime();
    [self beginPeriodIfNeededAt:start];
    if (_statCount < 512) _statFrameMs[_statCount++] = (end - start) * 1000.0;
    _statPresentMs += (presented - start) * 1000.0;
    _statRenderMs += (end - presented) * 1000.0;
    double split[kSplitValues] = {0};
    uint32_t written = bpk_view_timing(_host, split, kSplitValues);
    for (uint32_t i = 0; i < written && i < kSplitStages; i++) _statSplitMs[i] += split[i];
    if (written >= kSplitStages + 2) {
        _statDataBytes = split[kSplitStages];
        _statTileBytes = split[kSplitStages + 1];
    }
    _statGpuPassMs = written > kSplitGpuPass ? split[kSplitGpuPass] : -1;
    for (uint32_t i = 0; i < kGpuCounts; i++)
        _statGpuCounts[i] = written > kSplitGpuCounts + i ? split[kSplitGpuCounts + i] : 0;
    for (uint32_t i = 0; i < kGpuRejectKinds; i++)
        _statGpuRejects[i] = written > kSplitGpuRejects + i ? split[kSplitGpuRejects + i] : 0;
    _statGpuPassOrderMs = written > kSplitGpuOrderMs ? split[kSplitGpuOrderMs] : 0;
    [self reportShaderTest];
    _statRenders++;
    [self flushRecordAt:end width:width height:height];
}

/// Prints the frame record once its period is 1 s or longer, then opens the next period. One line:
/// {"bubblepopFrames":n,"seconds":s,"fps":f,"frameMsMedian":m,"frameMsMax":x,
///  "presentationMsMean":p,"renderMsMean":r,"animated":a,"width":w,"height":h,
///  "ticks":t,"renders":c,"turns":u,"skipped":k,
///  "engineMsMean":..,"decodeMsMean":..,"planMsMean":..,"uploadMsMean":..,"acquireMsMean":..,
///  "encodeMsMean":..,"submitMsMean":..,"presentMsMean":..,"dataBytes":d,"tileBytes":b,
///  "gpuPassMs":g,"gpuPassChosen":..,"gpuPassSamples":..,"gpuPassRejects":..,"gpuPassMapFailures":..,
///  "gpuPassRejectZero":..,"gpuPassRejectMax":..,"gpuPassRejectOrder":..,
///  "tickMsMedian":i,"displayHz":z,"preferredHz":p,"tickIntervalMs":v,
///  "callbackLateMsMax":k,"timeStepMsMin":a,"timeStepMsMax":b,"timeSteps":n,"frameTime":"..","cpuMs":c,"cpuShare":q,"thermal":"..","lowPower":l,"scale":x,
///  "shaderTest":"..","gpuLoop":l,"gpuPassOrderMs":o,"frameLatency":n}.
/// - bubblepopFrames: render calls with a frame time in the period (at most 512). seconds: length
///   of the period. fps: bubblepopFrames / seconds.
/// - frameMsMedian, frameMsMax (ms): frame time, as in recordFrameFrom:. presentationMsMean (ms):
///   its presentation turn part. renderMsMean (ms): its bpk_view_render part. Means over frames.
/// - animated: entries of the page's animated list. width, height: drawable size in pixels.
/// - ticks: CADisplayLink callbacks. renders: bpk_view_render calls. turns: presentation turns
///   that ran. skipped: drawFrame calls that made no render call (the rule in drawFrame).
/// - engineMsMean to presentMsMean (ms): means over the renders of the period of the stage times
///   from bpk_view_timing (defined at bpk_view_timing in view-host/src/lib.rs and at
///   gpu::FrameTiming). A failed render counts with 0 for the stages that it did not reach.
///   acquireMsMean holds the wait for a free drawable.
/// - dataBytes, tileBytes (bytes): the scene buffers written by the last render.
/// - gpuPassMs (ms): GPU time of the render pass of the last valid sample of the view host
///   (timestamp queries, at most one frame each 500 ms, read back with no wait); -1 when there is
///   none. gpuPassChosen, gpuPassSamples, gpuPassRejects, gpuPassMapFailures: counts since start
///   (gpu::PassTimerCounts): frames measured, valid samples read, samples not valid (a word 0 or
///   all bits set, or end before begin), map failures. gpuPassMs is new only in a record where
///   gpuPassSamples went up. gpuPassRejectZero, gpuPassRejectMax, gpuPassRejectOrder: the rejects
///   by reason (gpu::PassReject): a word all bits set (MTLCounterErrorValue; checked first), a
///   word 0, end before begin. Their sum is gpuPassRejects.
/// - tickMsMedian (ms): median interval between successive display link timestamps.
///   displayHz: maximumFramesPerSecond of the screen. preferredHz: the preferred rate that the
///   display link asks for (kDisplayHzKey, default 60; kDisplayMaximumHz in the GPU loop). The
///   display may give fewer ticks: compare frames with `ticks`, not with preferredHz.
/// - tickIntervalMs (ms): targetTimestamp minus timestamp of the last display link tick (16.7,
///   11.1 or 8.3). callbackLateMsMax (ms): largest delay of a callback after its tick's
///   timestamp in the period. timeStepMsMin, timeStepMsMax (ms): smallest and largest step of the
///   animation time between two consecutive frames that the engine made (result 1; compositeSame
///   and skipped ticks do not count); timeSteps: the number of such steps (0: both are 0).
///   frameTime: the frame time rule, "target" or "callback" (kFrameTimeKey).
/// - cpuMs (ms): CPU time of the process in the period (getrusage, user plus system).
///   cpuShare: cpuMs / (seconds * 1000); above 1 when more than one core works.
/// - thermal: NSProcessInfo thermalState (nominal, fair, serious, critical). lowPower: Low Power
///   Mode, true or false. Both are read at the end of the period.
/// - scale: pixels per point of the drawable at the last frame of the period (renderScale; a test
///   option can lower it, and the scale rule kAnimationScaleKey lowers it while an animation runs).
/// - shaderTest: the name of the test shader change that the GPU runs (kShaderTestKey), or "none"
///   when there is no option or the change was not applied. A record with a name is not a record
///   of the product.
/// - gpuLoop: true when the frames of the period are redraws of one scene (kGpuLoopKey): no turn
///   and no engine call, so turns, engineMsMean and presentationMsMean are 0; fps and tickMsMedian
///   give the redraw rate, set by the larger of the GPU pass time and the display interval. Not a
///   frame rate of the product. false otherwise.
/// - gpuPassOrderMs (ms): begin minus end of the last timer sample rejected because end was before
///   begin (gpuPassRejectOrder); 0 when there is none.
/// - frameLatency: desired_maximum_frame_latency of the surface (1, 2 or 3; kFrameLatencyKey,
///   default 2). With 1 there are two drawables, and a frame whose engine call and wait for the
///   drawable (acquireMsMean) add to more than one display interval takes two.
/// - footprintMb, footprintPeakMb, threads: memory and threads of the process at the end of the
///   period (addMemory); footprintPeakMb only when the SDK and the kernel give it.
/// - threadCpu: only with kThreadCpuKey: CPU time of the period by thread group (ms), with
///   "process", the same period's cpuMs, so that "sum" can be checked against it (BubblePopThreads.h).
/// - frameClass: only with kFrameStatsKey, and only when a reply of the period had it: an object,
///   the counts by class (countFrameClass).
/// - audioState, audioContexts, audioFramesPlayed, audioUnderruns, sinkRuns, sinkFramesRead,
///   sinkUnderruns, sinkSilent: only when the page has a sound context (addSoundTo:).
/// - compositeFrames, compositeSameFrames, fallbackFrames, fallbackReasons, rastersMade, rasterPx,
///   textureBytes, textureBytesPeak, compositeOpsMean, compositeOpsMax, gpuRasterMs,
///   gpuCompositeMs, compositeErrors: only with kLayersKey (addLayersTo:). A compositeSame render
///   call is not in bubblepopFrames, renders or the frame times.
/// When a period has no frame, the frame fields are 0.
- (void)flushRecordAt:(CFTimeInterval)now width:(uint32_t)width height:(uint32_t)height {
    [self beginPeriodIfNeededAt:now];
    double seconds = now - _statStart;
    if (seconds < 1.0) return;
    double cpuNow = processCpuMs();
    double cpuMs = cpuNow - _statCpuStartMs;
    double frames[512];
    memcpy(frames, _statFrameMs, sizeof(double) * (size_t)_statCount);
    double frameMedian = median(frames, _statCount);
    double frameMax = _statCount > 0 ? frames[_statCount - 1] : 0;
    double ticks[512];
    memcpy(ticks, _statTickMs, sizeof(double) * (size_t)_statTickCount);
    double tickMedian = median(ticks, _statTickCount);
    int perFrame = _statCount > 0 ? _statCount : 1;
    int perRender = _statRenders > 0 ? _statRenders : 1;
    double split[kSplitStages];
    for (int i = 0; i < kSplitStages; i++) split[i] = _statSplitMs[i] / perRender;
    // The fields that a record has only in some runs, after frameLatency.
    NSMutableDictionary *more = [NSMutableDictionary dictionary];
    addMemory(more);
    if (_memoryOwners) {
        NSDictionary<NSString *, NSNumber *> *owners = BubblePopMemoryOwners();
        if (owners) {
            more[@"memoryOwners"] = owners;
            if (more[@"footprintMb"])
                more[@"unmappedMb"] = @(round(([more[@"footprintMb"] doubleValue] -
                    owners[@"mappedMb"].doubleValue) * 10.0) / 10.0);
        }
    }
    if (_threadCpu) {
        NSDictionary *threadCpu = BubblePopThreadCpu(_threadCpuLast, cpuMs);
        if (threadCpu) more[@"threadCpu"] = threadCpu;
    }
    if (_statFrameClass.count) more[@"frameClass"] = [_statFrameClass copy];
    [self addSoundTo:more width:width height:height];
    [self addLayersTo:more];
    [self addWebDriverTo:more];
    NSString *moreText = more.count ? jsonString(more) : nil;
    NSString *tail = moreText.length > 2
        ? [@"," stringByAppendingString:[moreText substringWithRange:NSMakeRange(1, moreText.length - 2)]] : @"";
    fprintf(stderr, "{\"bubblepopFrames\":%d,\"seconds\":%.3f,\"fps\":%.1f,\"frameMsMedian\":%.1f,"
        "\"frameMsMax\":%.1f,\"presentationMsMean\":%.1f,\"renderMsMean\":%.1f,\"animated\":%lu,"
        "\"width\":%u,\"height\":%u,\"ticks\":%d,\"renders\":%d,\"turns\":%d,\"skipped\":%d,"
        "\"engineMsMean\":%.2f,\"decodeMsMean\":%.2f,\"planMsMean\":%.2f,\"uploadMsMean\":%.2f,"
        "\"acquireMsMean\":%.2f,\"encodeMsMean\":%.2f,\"submitMsMean\":%.2f,\"presentMsMean\":%.2f,"
        "\"dataBytes\":%.0f,\"tileBytes\":%.0f,\"gpuPassMs\":%.3f,\"gpuPassChosen\":%.0f,"
        "\"gpuPassSamples\":%.0f,\"gpuPassRejects\":%.0f,\"gpuPassMapFailures\":%.0f,"
        "\"gpuPassRejectZero\":%.0f,\"gpuPassRejectMax\":%.0f,\"gpuPassRejectOrder\":%.0f,"
        "\"tickMsMedian\":%.2f,\"displayHz\":%ld,\"preferredHz\":%d,"
        "\"tickIntervalMs\":%.1f,\"callbackLateMsMax\":%.1f,\"timeStepMsMin\":%d,"
        "\"timeStepMsMax\":%d,\"timeSteps\":%d,\"frameTime\":\"%s\","
        "\"cpuMs\":%.1f,\"cpuShare\":%.2f,\"thermal\":\"%s\",\"lowPower\":%s,\"scale\":%.2f,"
        "\"shaderTest\":\"%s\",\"gpuLoop\":%s,\"gpuPassOrderMs\":%.3f,\"frameLatency\":%u%s}\n",
        _statCount, seconds, _statCount / seconds, frameMedian, frameMax,
        _statPresentMs / perFrame, _statRenderMs / perFrame, (unsigned long)_animated.count,
        width, height, _statTicks, _statRenders, _statTurns, _statSkipped,
        split[0], split[1], split[2], split[3], split[4], split[5], split[6], split[7],
        _statDataBytes, _statTileBytes, _statGpuPassMs, _statGpuCounts[0], _statGpuCounts[1],
        _statGpuCounts[2], _statGpuCounts[3], _statGpuRejects[0], _statGpuRejects[1],
        _statGpuRejects[2], tickMedian,
        (long)self.window.screen.maximumFramesPerSecond,
        _gpuLoop ? (int)kDisplayMaximumHz : _displayHz,
        _tickIntervalMs, _statLateMax, (int)_statStepMin, (int)_statStepMax, _statSteps,
        BubblePopFrameTimeName(_frameTimeMode),
        cpuMs, cpuMs / (seconds * 1000.0), thermalName(),
        [NSProcessInfo.processInfo isLowPowerModeEnabled] ? "true" : "false", _lastScale,
        _shaderTestState == 1 ? _shaderTest.UTF8String : "none",
        _gpuLoop ? "true" : "false", _statGpuPassOrderMs, bpk_view_frame_latency(_host),
        tail.UTF8String);
    [self resetPeriod];
    _statStart = now;
    _statCpuStartMs = cpuNow;
}

/// The display link was removed: prints {"bubblepopIdle":{"seconds":S,"cpuMs":C,"thermal":".."}}
/// for the open record period (S in seconds, C in ms of process CPU time) and starts the idle
/// time. No timer runs while idle.
- (void)beginIdle {
    if (_idleStart != 0) return;
    CFTimeInterval now = CACurrentMediaTime();
    double cpuNow = processCpuMs();
    double seconds = _statStart != 0 ? now - _statStart : 0;
    double cpuMs = _statStart != 0 ? cpuNow - _statCpuStartMs : 0;
    fprintf(stderr, "{\"bubblepopIdle\":{\"seconds\":%.3f,\"cpuMs\":%.1f,\"thermal\":\"%s\"}}\n",
        seconds, cpuMs, thermalName());
    [self resetPeriod];
    _idleStart = now;
    _idleCpuStartMs = cpuNow;
}

/// Work starts again: prints {"bubblepopIdleEnded":{"seconds":S,"cpuMs":C}}, the length of the
/// idle time and the process CPU time used in it (near 0 when the view did no work).
- (void)endIdle {
    if (_idleStart == 0) return;
    CFTimeInterval now = CACurrentMediaTime();
    fprintf(stderr, "{\"bubblepopIdleEnded\":{\"seconds\":%.3f,\"cpuMs\":%.1f}}\n",
        now - _idleStart, processCpuMs() - _idleCpuStartMs);
    _idleStart = 0;
    [self resetPeriod];
}

/// Diagnostics: one picture of the window, 3 s after start, in Documents/window.png (copied off
/// the phone with `devicectl device copy from --domain-type appDataContainer`).
/// A picture of the window. `asked`: the snapshot time; `viewMs` and `pageClock`: the view time
/// and page clock of this frame; `shown`: this frame was presented. The picture is of what is on
/// the screen, which can be the frame before (the console line gives both page clocks).
- (void)writeSnapshotAsked:(uint64_t)asked viewMs:(uint64_t)viewMs pageClock:(uint64_t)pageClock
                     shown:(BOOL)shown {
    UIWindow *window = self.window;
    if (!window) return;
    UIGraphicsImageRenderer *renderer = [[UIGraphicsImageRenderer alloc] initWithBounds:window.bounds];
    UIImage *image = [renderer imageWithActions:^(UIGraphicsImageRendererContext *context) {
        (void)context;
        [window drawViewHierarchyInRect:window.bounds afterScreenUpdates:NO];
    }];
    NSURL *dir = [NSFileManager.defaultManager URLsForDirectory:NSDocumentDirectory inDomains:NSUserDomainMask].firstObject;
    NSString *name = _snapshotNamed ? [NSString stringWithFormat:@"window-%llu.png", asked] : @"window.png";
    NSURL *file = [dir URLByAppendingPathComponent:name];
    BOOL ok = [UIImagePNGRepresentation(image) writeToURL:file atomically:YES];
    NSString *line = jsonString(@{@"bubblepopSnapshot": file.path ?: @"", @"ok": @(ok ? 1 : 0),
        @"atMs": @(asked), @"viewMs": @(viewMs),
        @"wallMs": @(round((CACurrentMediaTime() - _wallStart) * 100000.0) / 100.0),
        @"pageClockMs": @(pageClock), @"scriptClockMs": @(_scriptClock),
        @"framePresented": @(shown), @"previousShownViewMs": @(_shownViewMs),
        @"previousShownPageClockMs": @(_shownPageClockMs), @"scale": @(_lastScale)});
    if (line) fprintf(stderr, "%s\n", line.UTF8String);
}

- (void)displayFrame:(CADisplayLink *)link {
    if ([self asyncLoop]) {
        [self asyncTick:link];
        return;
    }
    CFTimeInterval callbackStart = CACurrentMediaTime();
    [self beginPeriodIfNeededAt:callbackStart];
    _tickTimestamp = link.timestamp;
    _tickTarget = link.targetTimestamp;
    _tickIntervalMs = (link.targetTimestamp - link.timestamp) * 1000.0;
    double late = (callbackStart - link.timestamp) * 1000.0;
    // The start line: the first tick at or after the first submit is the earliest time at which
    // that frame can be on the display.
    if (!_startPrinted && BubblePopStartupMarks[kStartupSubmitted] > 0 &&
        link.timestamp >= BubblePopStartupMarks[kStartupSubmitted]) {
        BubblePopStartupMarks[kStartupPresented] = link.timestamp;
        [self printStartLine];
    }
    if (late > _statLateMax) _statLateMax = late;
    _statTicks++;
    if (_lastTickTimestamp > 0 && _statTickCount < 512)
        _statTickMs[_statTickCount++] = (link.timestamp - _lastTickTimestamp) * 1000.0;
    _lastTickTimestamp = link.timestamp;
    if (_navigationLoading && _host) [self pollNavigation];
    if (_host && link.timestamp - _podPolled >= 0.5) {
        _podPolled = link.timestamp;
        // A sync ended (redraw), or the new tab page was made again with new feed items
        // (navigated: take the document as after a navigation).
        uint32_t podBits = bpk_view_poll_pod(_host);
        if (podBits & kBrowserNavigated) [self takeNavigatedDocument];
        if (podBits & (kBrowserRedraw | kBrowserNavigated)) _needsRender = YES;
    }
    [self stepFlingTo:link.targetTimestamp];
    [self drawFrame];
}

/// The end of a network navigation (bpk_view_poll_navigation): the new document, or the failure
/// that the chrome shows. Until then the old page stays and the chrome shows the loading state.
- (void)pollNavigation {
    uint32_t bits = bpk_view_poll_navigation(_host);
    _navigationLoading = (bits & kBrowserLoading) != 0;
    if (!_navigationLoading)
        fprintf(stderr, "{\"bubblepopNavigation\":\"end\",\"bits\":%u}\n", bits);
    if (bits & kBrowserNavigated) [self takeNavigatedDocument];
    if (bits & (kBrowserRedraw | kBrowserNavigated)) _needsRender = YES;
}

#pragma mark - Long press and tabs (issue 1473)

/// Browser mode only: a long press (0.5 s, UIKit's default) asks the engine for its menu.
- (void)installLongPress:(BOOL)on {
    for (UIGestureRecognizer *recognizer in self.gestureRecognizers)
        if ([recognizer.name isEqualToString:@"BubblePopLongPress"]) [self removeGestureRecognizer:recognizer];
    if (!on) return;
    UILongPressGestureRecognizer *press =
        [[UILongPressGestureRecognizer alloc] initWithTarget:self action:@selector(pageLongPress:)];
    press.name = @"BubblePopLongPress";
    press.minimumPressDuration = kLongPressSeconds;
    [self addGestureRecognizer:press];
}

/// The view controller that presents a sheet: the top one of the window.
- (UIViewController *)presenter {
    UIViewController *top = self.window.rootViewController;
    while (top.presentedViewController) top = top.presentedViewController;
    return top;
}

/// A long press on the page: the engine opens its touch menu for the link under the press and
/// draws it over the page (WebShell.openPopup); its rows take the taps that follow (browserInput).
/// A press that the engine does not take shows nothing.
- (void)pageLongPress:(UILongPressGestureRecognizer *)press {
    if (press.state != UIGestureRecognizerStateBegan || !_host) return;
    CGPoint at = [press locationInView:self];
    if ([self asyncLoop]) {
        if (_async) bpk_async_long_press(_async, at.x, at.y);
        [self wakeAsync];
        return;
    }
    NSDictionary *menu = takeJSONReply(bpk_view_context_menu(_host, at.x, at.y), bpk_view_runtime_free);
    if (![menu isKindOfClass:NSDictionary.class] || ![menu[@"handled"] boolValue]) return;
    [self takeBrowserBits:kBrowserRedraw];
}

/// The platform part of a row of the engine's touch menu (bpk_view_host_action): the text goes
/// to the system pasteboard, or the address to the share sheet. Lean chose the row and the text.
- (void)takeHostAction {
    if ([self asyncLoop] && !_async) return;
    NSDictionary *action = takeJSONReply(_async ? bpk_async_host_action(_async) : bpk_view_host_action(_host),
        bpk_view_runtime_free);
    if (![action isKindOfClass:NSDictionary.class]) return;
    if ([action[@"podToken"] isKindOfClass:NSString.class]) {
        savePodToken(action[@"podToken"]);
        return;
    }
    if ([action[@"copy"] isKindOfClass:NSString.class]) {
        UIPasteboard.generalPasteboard.string = action[@"copy"];
        return;
    }
    if ([action[@"haptic"] isKindOfClass:NSString.class]) {
        // A haptic that the engine asks for on a press, with "Haptics: on" (issue 1609). A light
        // impact is the feedback of a tap on a control (Apple Human Interface Guidelines, Playing
        // haptics).
        UIImpactFeedbackGenerator *haptic = [[UIImpactFeedbackGenerator alloc]
            initWithStyle:UIImpactFeedbackStyleLight];
        [haptic impactOccurred];
        return;
    }
    if ([action[@"paste"] isKindOfClass:NSString.class]) {
        // The text of a paste that a system control started (paste:, pasteItemProviders:) has no
        // prompt. A paste that only the engine's menu row "Paste" started reads the pasteboard
        // here, and iOS asks the person "Allow Paste" (issue 1555).
        BOOL granted = _pasteGranted && CACurrentMediaTime() - _grantedPasteAt < 5.0;
        NSString *text = granted ? _grantedPaste : UIPasteboard.generalPasteboard.string;
        _pasteGranted = NO;
        _grantedPaste = nil;
        if (_async) {
            bpk_async_paste(_async, [action[@"paste"] UTF8String], text ? text.UTF8String : NULL);
            [self wakeAsync];
            return;
        }
        BOOL wasFocused = _addressFocused;
        [self fieldWillChange:wasFocused];
        uint32_t bits = bpk_view_paste(_host, [action[@"paste"] UTF8String], text ? text.UTF8String : NULL);
        [self fieldDidChange:wasFocused || (bits & kBrowserAddressFocused)];
        [self takeBrowserBits:bits];
        [self showKeyboard:(bits & kBrowserAddressFocused) != 0];
        return;
    }
    if (![action[@"share"] isKindOfClass:NSString.class]) return;
    NSURL *url = [NSURL URLWithString:action[@"share"]];
    NSArray *items = url ? @[url] : @[action[@"share"]];
    UIActivityViewController *sheet = [[UIActivityViewController alloc] initWithActivityItems:items
        applicationActivities:nil];
    sheet.popoverPresentationController.sourceView = self;
    sheet.popoverPresentationController.sourceRect = CGRectMake(self.bounds.size.width / 2, self.bounds.size.height / 2, 1, 1);
    [[self presenter] presentViewController:sheet animated:YES completion:nil];
}

/// The kBrowser* bits of a menu or tab choice.
- (void)takeBrowserBits:(uint32_t)bits {
    if (bits & kBrowserLoading) _navigationLoading = YES;
    if (bits & kBrowserNavigated) [self takeNavigatedDocument];
    if (bits & (kBrowserRedraw | kBrowserNavigated | kBrowserLoading)) {
        _needsRender = YES;
        [self setNeedsLayout];
    }
}

#pragma mark - Asynchronous host (issue 1505)

/// The asynchronous host (kAsyncLoopKey): -BubblePopAsyncLoop 1 on, 0 off; with no value, on in
/// browser mode, the app's default (pages from the network, whose layout can take a second: a
/// 1,008 ms "Blown CA Fence Hang" on the Guardian home page, 2026-12-07), and off with
/// -BubblePopBrowser 0. The records of the asynchronous host are those of frame_loop.rs
/// (bubblepopFrames with compositeSame, bubblepopMain, bubblepopFrameSplit); the layers, sound,
/// memory, trace, snapshot, WebDriver, touch-script timing and GPU-loop records and options are
/// written only by the main-thread loop of this file: use -BubblePopAsyncLoop 0 for them.
/// Decided once, at the first layout or tick.
- (BOOL)asyncLoop {
    if (_asyncMode == 0) {
        NSNumber *set = [NSUserDefaults.standardUserDefaults objectForKey:kAsyncLoopKey];
        BOOL on = set ? [NSUserDefaults.standardUserDefaults integerForKey:kAsyncLoopKey] != 0 : self.browserChrome;
        _asyncMode = on ? 1 : 2;
        fprintf(stderr, "{\"bubblepopAsyncLoop\":%s}\n", on ? "true" : "false");
    }
    return _asyncMode == 1;
}

/// Starts the render thread with the first document; from now on it owns _host.
- (BOOL)startAsync {
    if (_async) return YES;
    if (!_host || !self.window) return NO;
    CGFloat native = self.window.screen.nativeScale;
    CAMetalLayer *metal = (CAMetalLayer *)self.layer;
    self.contentScaleFactor = native;
    metal.contentsScale = native;
    _async = bpk_async_create(_host, (__bridge void *)metal, _document.UTF8String,
        self.documentURL.length ? self.documentURL.UTF8String : "", self.bundledPageName.UTF8String,
        self.browserChrome ? 1 : 0, self.permitAudioWithoutActivation ? 1 : 0, _layers ? 1 : 0);
    if (!_async) {
        fprintf(stderr, "{\"bubblepopAsyncLoop\":\"notStarted\"}\n");
        return NO;
    }
    // The scripted touches (kTapsKey) count from the start of the document, as in
    // startDocumentWidth: of the main-thread loop.
    [self scheduleTouchScript];
    return YES;
}

/// Turns the display link on: an input, a layout or a surface change asks for a frame.
- (void)wakeAsync {
    if (!self.window) return;
    if (!_displayLink) {
        _displayLink = [CADisplayLink displayLinkWithTarget:self selector:@selector(displayFrame:)];
        _displayLink.preferredFrameRateRange = [self frameRateRange];
        [_displayLink addToRunLoop:NSRunLoop.mainRunLoop forMode:NSRunLoopCommonModes];
    }
    _displayLink.paused = NO;
}

/// One display tick: the facts go to the render thread (bpk_async_tick returns at once); the
/// answer bits are those of the messages that the render thread has finished.
- (void)asyncTick:(CADisplayLink *)link {
    if (![self startAsync]) return;
    if (link.timestamp - _asyncDeviceAt >= 1.0) {
        _asyncDeviceAt = link.timestamp;
        NSProcessInfo *info = NSProcessInfo.processInfo;
        bpk_async_device(_async, (uint64_t)os_proc_available_memory(), _memoryWarning ? 1 : 0,
            info.lowPowerModeEnabled ? 1 : 0, (uint32_t)info.thermalState, thermalName(),
            (double)self.window.screen.maximumFramesPerSecond);
        _memoryWarning = NO;
    }
    CGSize bounds = self.bounds.size;
    uint32_t bits = bpk_async_tick(_async, link.timestamp, link.targetTimestamp, bounds.width, bounds.height,
        self.window.screen.nativeScale);
    if (self.browserChrome) {
        BOOL focused = (bits & kAsyncKeyboard) != 0;
        if (bits & kAsyncFieldChanged) {
            [self fieldWillChange:_addressFocused || focused];
            [self fieldDidChange:_addressFocused || focused];
        }
        if (focused != _addressFocused) [self showKeyboard:focused];
    }
    if (bits & kAsyncHostAction) [self takeHostAction];
    [self pinchAfterTick:bits];
    if (!(bits & kAsyncTickAgain) && !_pinchSettling) {
        _displayLink.paused = YES;
        [self setScrollRate:NO];
    }
}

/// A one-finger pan (bpk_async_pan: 1 began, 2 moved, 3 ended with the speed, 4 cancelled).
- (void)asyncPan:(UIPanGestureRecognizer *)pan {
    if (_async) {
        UIGestureRecognizerState state = pan.state;
        if (state == UIGestureRecognizerStateBegan || state == UIGestureRecognizerStateChanged) {
            double dy = [pan translationInView:self].y;
            [pan setTranslation:CGPointZero inView:self];
            bpk_async_pan(_async, state == UIGestureRecognizerStateBegan ? 1 : 2, dy, 0, CACurrentMediaTime());
            [self setScrollRate:YES];
        } else if (state == UIGestureRecognizerStateEnded) {
            double velocity = [pan velocityInView:self].y / 1000.0;
            CFTimeInterval now = _displayLink && _displayLink.targetTimestamp > 0 ? _displayLink.targetTimestamp
                : CACurrentMediaTime();
            bpk_async_pan(_async, 3, 0, velocity, now);
        } else if (state == UIGestureRecognizerStateCancelled || state == UIGestureRecognizerStateFailed) {
            bpk_async_pan(_async, 4, 0, 0, CACurrentMediaTime());
            [self setScrollRate:NO];
        }
    }
    [self wakeAsync];
}
@end
