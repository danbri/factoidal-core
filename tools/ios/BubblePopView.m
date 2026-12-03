#import "BubblePopView.h"
#import <QuartzCore/CAMetalLayer.h>
#import <Metal/Metal.h>
#import <AVFoundation/AVFoundation.h>
#import <math.h>
#import <stdio.h>
#import <stdlib.h>

typedef struct ViewHost ViewHost;
extern ViewHost *bpk_view_create(void);
extern void bpk_view_destroy(ViewHost *);
extern void bpk_view_presented(ViewHost *);
extern uint64_t bpk_view_elapsed(const ViewHost *);
extern int32_t bpk_view_render(ViewHost *, void *, const char *, const char *, uint32_t, uint32_t, uint8_t *);
extern char *bpk_view_query(const ViewHost *, const char *, const char *, uint32_t, uint32_t);
extern void web_render_free(void *);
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
static const NSUInteger kBubblePopStepsPerMs = 7000;

// A presentation turn that takes longer than this gets one line on standard error.
static const double kSlowTurnMs = 100.0;

@implementation BubblePopView {
    ViewHost *_host;
    NSString *_document;
    CADisplayLink *_displayLink;
    BOOL _started;
    NSNumber *_scriptSession;
    NSNumber *_scriptWake;
    uint64_t _scriptInitialClock;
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
    // The touch that is down, as a WebDriver pointer input source of the page (Lean does the hit
    // test and decides user activation: WebScripts.performInput).
    BOOL _pointerDown;
    BOOL _reportedView;
    BOOL _snapshotTaken;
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
        static dispatch_once_t audioOnce;
        dispatch_once(&audioOnce, ^{
            lean_internal_set_thread_stack_size((size_t)64 << 20);
            prepareAudio();
        });
        self.multipleTouchEnabled = NO;
        _host = bpk_view_create();
        if (!_host) return nil;
        _document = [document copy];
        CAMetalLayer *metal = (CAMetalLayer *)self.layer;
        metal.pixelFormat = MTLPixelFormatBGRA8Unorm;
        metal.framebufferOnly = YES;
        metal.opaque = YES;
    }
    return self;
}

- (void)dealloc {
    [_displayLink invalidate];
    bpk_view_destroy(_host);
}

- (void)didMoveToWindow {
    [super didMoveToWindow];
    if (!self.window) {
        [_displayLink invalidate];
        _displayLink = nil;
    } else {
        [self setNeedsLayout];
    }
}

- (void)layoutSubviews {
    [super layoutSubviews];
    [self drawFrame];
}

static NSString *jsonString(NSDictionary *request) {
    NSData *data = [NSJSONSerialization dataWithJSONObject:request options:0 error:NULL];
    return data ? [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding] : nil;
}

- (NSDictionary *)query:(NSDictionary *)request html:(NSString *)html
                   width:(uint32_t)width height:(uint32_t)height {
    NSString *encoded = jsonString(request);
    if (!encoded) return nil;
    char *reply = bpk_view_query(_host, html.UTF8String, encoded.UTF8String, width, height);
    if (!reply) return nil;
    NSData *data = [NSData dataWithBytes:reply length:strlen(reply)];
    web_render_free(reply);
    id result = [NSJSONSerialization JSONObjectWithData:data options:0 error:NULL];
    return [result isKindOfClass:NSDictionary.class] ? result : nil;
}

/// The fields of a script turn that the frame loop keeps (an `actions` turn as for a presentation turn).
- (void)takeTurn:(NSDictionary *)turn {
    if (!turn) return;
    _scriptWake = [turn[@"nextWake"] isKindOfClass:NSNumber.class] ? turn[@"nextWake"] : nil;
    if ([turn[@"clock"] isKindOfClass:NSNumber.class]) _scriptClock = [turn[@"clock"] unsignedLongLongValue];
    if ([turn[@"animated"] isKindOfClass:NSArray.class]) _animated = turn[@"animated"];
    if ([turn[@"commands"] isKindOfClass:NSArray.class]) _commands = turn[@"commands"];
    NSArray *logs = [turn[@"logs"] isKindOfClass:NSArray.class] ? turn[@"logs"] : nil;
    for (id line in logs)
        if ([line isKindOfClass:NSString.class]) fprintf(stderr, "{\"bubblepopLog\":%s}\n", jsonString(@{@"l": line}).UTF8String);
}

/// One touch step as WebDriver Perform Actions on the page's touch input source, at the point in
/// CSS pixels (UIKit points are CSS pixels: zoomUnit is the screen scale). The engine's Lean code
/// hit-tests the point, dispatches pointer and click events and gives the page user activation
/// (which a page needs to start an AudioContext, unless the start request has
/// dangerouslyPermitAudio).
- (void)pointer:(NSArray *)steps phase:(NSString *)phase at:(CGPoint)point {
    if (!_host || !_scriptSession) {
        fprintf(stderr, "{\"bubblepopTouch\":\"%s\",\"dropped\":\"%s\"}\n", phase.UTF8String,
            _host ? "no script session" : "no host");
        return;
    }
    CFTimeInterval begin = CACurrentMediaTime();
    CGFloat scale = self.window.screen.nativeScale;
    uint32_t width = (uint32_t)ceil(self.bounds.size.width * scale);
    uint32_t height = (uint32_t)ceil(self.bounds.size.height * scale);
    NSMutableArray *actions = [NSMutableArray arrayWithObject:@{@"type": @"pointerMove",
        @"x": @(lround(point.x)), @"y": @(lround(point.y)), @"origin": @"viewport"}];
    [actions addObjectsFromArray:steps];
    NSDictionary *turn = [self query:@{@"op": @"scriptSession", @"action": @"actions",
        @"session": _scriptSession, @"zoomUnit": @((uint32_t)lround(scale * 100.0)),
        @"actions": @[@{@"type": @"pointer", @"id": @"touch1",
            @"parameters": @{@"pointerType": @"touch"}, @"actions": actions}]}
        html:@"" width:width height:height];
    [self reportTouch:phase at:point turn:turn ms:(CACurrentMediaTime() - begin) * 1000.0];
    [self takeTurn:turn];
    [self setNeedsLayout];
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
/// error, inputError, errors, logs, clickDefault, clickHref, changed, nextWake; instructions and
/// stepsPerMs, the BubblePopJS steps of the turn and their rate}. The reply has
/// no field for user activation or for the events dispatched (WebScripts.turnAnswerOf).
- (void)reportTouch:(NSString *)phase at:(CGPoint)point turn:(NSDictionary *)turn ms:(double)ms {
    NSMutableDictionary *line = [@{@"bubblepopTouch": phase, @"x": @(point.x), @"y": @(point.y),
        @"ms": @(round(ms * 10.0) / 10.0)} mutableCopy];
    if (!turn) {
        line[@"reply"] = @"none";
    } else {
        line[@"keys"] = [turn.allKeys sortedArrayUsingSelector:@selector(compare:)];
        for (NSString *key in @[@"error", @"inputError", @"errors", @"logs", @"clickDefault",
                                @"clickHref", @"changed", @"nextWake"])
            if (turn[key]) line[key] = turn[key];
        addRate(line, turn, ms);
    }
    NSString *text = jsonString(line);
    fprintf(stderr, "%s\n", text ? text.UTF8String : "{\"bubblepopTouch\":\"unencodable\"}");
}

- (void)touchesBegan:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    (void)event;
    if (_pointerDown) return;
    _pointerDown = YES;
    [self pointer:@[@{@"type": @"pointerDown", @"button": @0}] phase:@"down" at:[touches.anyObject locationInView:self]];
}

- (void)touchesMoved:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    (void)event;
    if (_pointerDown) [self pointer:@[] phase:@"move" at:[touches.anyObject locationInView:self]];
}

- (void)touchesEnded:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    (void)event;
    if (!_pointerDown) return;
    _pointerDown = NO;
    [self pointer:@[@{@"type": @"pointerUp", @"button": @0}] phase:@"up" at:[touches.anyObject locationInView:self]];
}

- (void)touchesCancelled:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    [self touchesEnded:touches withEvent:event];
}

- (void)updatePresentationAt:(uint64_t)time width:(uint32_t)width height:(uint32_t)height
                   zoomUnit:(uint32_t)zoomUnit {
    BOOL first = !_started;
    if (first) {
        _started = YES;
        // dangerouslyPermitAudio (Risk.audioWithoutActivation): a real-time AudioContext starts
        // with no user activation. Owner, 2026-12-03, verbatim: "we are in an app not a browser
        // showing untrusted web content and it is our browser engine, so we can suspend the rule
        // about needing a touch or click before audio engages." The app shows only its own bundled
        // page. The risk rule asks for a warning when the permit is on.
        fprintf(stderr, "{\"bubblepopAudio\":\"permit\",\"warning\":\"pages start real-time audio with no user activation\"}\n");
        NSDictionary *start = [self query:@{@"op": @"scriptSession", @"action": @"start",
            @"engine": @"bubblepop", @"url": @"about:blank", @"width": @(width), @"height": @(height),
            @"zoomUnit": @(zoomUnit), @"instructionsPerMs": @(kBubblePopStepsPerMs),
            @"dangerouslyPermitAudio": @YES}
            html:_document width:width height:height];
        if ([start[@"session"] isKindOfClass:NSNumber.class]) _scriptSession = start[@"session"];
        if ([start[@"commands"] isKindOfClass:NSArray.class]) _commands = start[@"commands"];
        if ([start[@"clock"] isKindOfClass:NSNumber.class]) _scriptClock = [start[@"clock"] unsignedLongLongValue];
        _scriptInitialClock = _scriptClock;
    }
    uint64_t elapsed = time > UINT64_MAX - _scriptInitialClock
        ? UINT64_MAX : time + _scriptInitialClock;
    if (!_scriptSession || (!first && (!_scriptWake || elapsed < _scriptWake.unsignedLongLongValue))) return;
    uint64_t advance = elapsed > _scriptClock ? elapsed - _scriptClock : 0;
    CFTimeInterval begin = CACurrentMediaTime();
    NSDictionary *turn = [self query:@{@"op": @"scriptSession", @"action": @"presentation",
        @"session": _scriptSession, @"ms": @(advance), @"full": @YES, @"zoomUnit": @(zoomUnit),
        @"compositor": @YES}
        html:@"" width:width height:height];
    double ms = (CACurrentMediaTime() - begin) * 1000.0;
    if (ms > kSlowTurnMs) {
        NSMutableDictionary *line = [@{@"bubblepopTurn": @"presentation",
            @"ms": @(round(ms * 10.0) / 10.0)} mutableCopy];
        addRate(line, turn, ms);
        for (NSString *key in @[@"error", @"errors", @"clock", @"nextWake"])
            if (turn[key]) line[key] = turn[key];
        NSString *text = jsonString(line);
        if (text) fprintf(stderr, "%s\n", text.UTF8String);
    }
    [self takeTurn:turn];
}

- (void)drawFrame {
    CGSize bounds = self.bounds.size;
    if (!_host || !self.window || bounds.width < 1 || bounds.height < 1) return;
    CGFloat scale = self.window.screen.nativeScale;
    self.contentScaleFactor = scale;
    CAMetalLayer *metal = (CAMetalLayer *)self.layer;
    metal.contentsScale = scale;
    uint32_t width = (uint32_t)ceil(bounds.width * scale);
    uint32_t height = (uint32_t)ceil(bounds.height * scale);
    uint32_t zoomUnit = (uint32_t)lround(scale * 100.0);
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
    metal.drawableSize = CGSizeMake(width, height);
    uint64_t time = bpk_view_elapsed(_host);
    CFTimeInterval frameStart = CACurrentMediaTime();
    [self updatePresentationAt:time width:width height:height zoomUnit:zoomUnit];
    CFTimeInterval presented = CACurrentMediaTime();
    NSMutableDictionary *request = [@{@"cpu": @NO, @"nativeAnimation": @YES,
        @"animationTime": @(time), @"checks": @NO, @"zoomUnit": @(zoomUnit)} mutableCopy];
    if (_animated) request[@"animated"] = _animated;
    if (_commands) request[@"commands"] = _commands;
    // The script clock of this frame: the engine computes the values of CSS animations of
    // transform and opacity at this time itself, with no presentation turn
    // (docs/designissues/2026-12-03-css-compositor.md).
    if (_scriptSession) request[@"timelineMs"] = @(time > UINT64_MAX - _scriptInitialClock
        ? UINT64_MAX : time + _scriptInitialClock);
    NSString *encoded = jsonString(request);
    if (!encoded) return;
    uint8_t nativeAnimation = 0;
    int32_t result = bpk_view_render(_host, (__bridge void *)metal, _document.UTF8String,
        encoded.UTF8String, width, height, &nativeAnimation);
    [self recordFrameFrom:frameStart presented:presented width:width height:height];
    if (result > 0) {
        _reportedRenderError = nil;
        bpk_view_presented(_host);
    }
    if (!_snapshotTaken && time > 3000) {
        _snapshotTaken = YES;
        [self writeSnapshot];
    }
    BOOL animating = nativeAnimation || _scriptWake != nil;
    if (animating && !_displayLink) {
        _displayLink = [CADisplayLink displayLinkWithTarget:self selector:@selector(displayFrame:)];
        [_displayLink addToRunLoop:NSRunLoop.mainRunLoop forMode:NSRunLoopCommonModes];
    } else if (!animating) {
        [_displayLink invalidate];
        _displayLink = nil;
    }
}

static int compareDoubles(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return x < y ? -1 : x > y;
}

/// Adds one frame to the record and prints the record once a second:
/// {"bubblepopFrames":n,"seconds":s,"fps":f,"frameMsMedian":m,"frameMsMax":x,
///  "presentationMsMean":p,"renderMsMean":r,"animated":a,"width":w,"height":h}.
/// frameMs is the engine and GPU work of drawFrame, from the presentation turn to
/// the end of the render call; it does not include the wait for the next display tick.
- (void)recordFrameFrom:(CFTimeInterval)start presented:(CFTimeInterval)presented
                  width:(uint32_t)width height:(uint32_t)height {
    CFTimeInterval end = CACurrentMediaTime();
    if (_statCount == 0 && _statStart == 0) _statStart = start;
    if (_statCount < 512) _statFrameMs[_statCount++] = (end - start) * 1000.0;
    _statPresentMs += (presented - start) * 1000.0;
    _statRenderMs += (end - presented) * 1000.0;
    double seconds = end - _statStart;
    if (seconds < 1.0 || _statCount == 0) return;
    double sorted[512];
    memcpy(sorted, _statFrameMs, sizeof(double) * (size_t)_statCount);
    qsort(sorted, (size_t)_statCount, sizeof(double), compareDoubles);
    fprintf(stderr, "{\"bubblepopFrames\":%d,\"seconds\":%.3f,\"fps\":%.1f,\"frameMsMedian\":%.1f,"
        "\"frameMsMax\":%.1f,\"presentationMsMean\":%.1f,\"renderMsMean\":%.1f,\"animated\":%lu,"
        "\"width\":%u,\"height\":%u}\n",
        _statCount, seconds, _statCount / seconds, sorted[_statCount / 2], sorted[_statCount - 1],
        _statPresentMs / _statCount, _statRenderMs / _statCount, (unsigned long)_animated.count,
        width, height);
    _statCount = 0;
    _statStart = end;
    _statPresentMs = 0;
    _statRenderMs = 0;
}

/// Diagnostics: one picture of the window, 3 s after start, in Documents/window.png (copied off
/// the phone with `devicectl device copy from --domain-type appDataContainer`).
- (void)writeSnapshot {
    UIWindow *window = self.window;
    if (!window) return;
    UIGraphicsImageRenderer *renderer = [[UIGraphicsImageRenderer alloc] initWithBounds:window.bounds];
    UIImage *image = [renderer imageWithActions:^(UIGraphicsImageRendererContext *context) {
        (void)context;
        [window drawViewHierarchyInRect:window.bounds afterScreenUpdates:NO];
    }];
    NSURL *dir = [NSFileManager.defaultManager URLsForDirectory:NSDocumentDirectory inDomains:NSUserDomainMask].firstObject;
    NSURL *file = [dir URLByAppendingPathComponent:@"window.png"];
    BOOL ok = [UIImagePNGRepresentation(image) writeToURL:file atomically:YES];
    fprintf(stderr, "{\"bubblepopSnapshot\":\"%s\",\"ok\":%d}\n", file.path.UTF8String, ok);
}

- (void)displayFrame:(CADisplayLink *)link {
    (void)link;
    [self drawFrame];
}
@end
