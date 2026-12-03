#import "BubblePopView.h"
#import <QuartzCore/CAMetalLayer.h>
#import <Metal/Metal.h>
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
}

+ (Class)layerClass {
    return CAMetalLayer.class;
}

- (instancetype)initWithDocument:(NSString *)document {
    self = [super initWithFrame:CGRectZero];
    if (self) {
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

- (void)updatePresentationAt:(uint64_t)time width:(uint32_t)width height:(uint32_t)height
                   zoomUnit:(uint32_t)zoomUnit {
    BOOL first = !_started;
    if (first) {
        _started = YES;
        NSDictionary *start = [self query:@{@"op": @"scriptSession", @"action": @"start",
            @"engine": @"bubblepop", @"url": @"about:blank", @"width": @(width), @"height": @(height),
            @"zoomUnit": @(zoomUnit)}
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
    NSDictionary *turn = [self query:@{@"op": @"scriptSession", @"action": @"presentation",
        @"session": _scriptSession, @"ms": @(advance), @"full": @YES, @"zoomUnit": @(zoomUnit),
        @"compositor": @YES}
        html:@"" width:width height:height];
    _scriptWake = [turn[@"nextWake"] isKindOfClass:NSNumber.class] ? turn[@"nextWake"] : nil;
    if ([turn[@"clock"] isKindOfClass:NSNumber.class]) _scriptClock = [turn[@"clock"] unsignedLongLongValue];
    if ([turn[@"animated"] isKindOfClass:NSArray.class]) _animated = turn[@"animated"];
    if ([turn[@"commands"] isKindOfClass:NSArray.class]) _commands = turn[@"commands"];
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

- (void)displayFrame:(CADisplayLink *)link {
    (void)link;
    [self drawFrame];
}
@end
