#import "BubblePopView.h"

typedef struct ViewHost ViewHost;
extern ViewHost *bpk_view_create(void);
extern void bpk_view_destroy(ViewHost *);
extern void bpk_view_presented(ViewHost *);
extern uint64_t bpk_view_elapsed(const ViewHost *);
extern char *bpk_view_query(const ViewHost *, const char *, const char *, uint32_t, uint32_t);
extern uint8_t *bpk_view_frame(const ViewHost *, const char *, const char *, uint32_t, uint32_t, uint32_t *);
extern void web_render_free(void *);

static uint32_t word(const uint8_t *bytes, NSUInteger index) {
    const uint8_t *p = bytes + 4 * index;
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

@implementation BubblePopView {
    ViewHost *_host;
    NSString *_document;
    UIImageView *_image;
    CADisplayLink *_displayLink;
    BOOL _started;
    NSNumber *_scriptSession;
    NSNumber *_scriptWake;
    uint64_t _scriptInitialClock;
    uint64_t _scriptClock;
    NSArray *_animated;
    NSArray *_commands;
    NSString *_reportedRenderError;
}

- (instancetype)initWithDocument:(NSString *)document {
    self = [super initWithFrame:CGRectZero];
    if (self) {
        _host = bpk_view_create();
        if (!_host) return nil;
        _document = [document copy];
        _image = [[UIImageView alloc] initWithFrame:self.bounds];
        _image.autoresizingMask = UIViewAutoresizingFlexibleWidth | UIViewAutoresizingFlexibleHeight;
        [self addSubview:_image];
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

- (void)updatePresentationAt:(uint64_t)time width:(uint32_t)width height:(uint32_t)height {
    BOOL first = !_started;
    if (first) {
        _started = YES;
        NSDictionary *start = [self query:@{@"op": @"scriptSession", @"action": @"start",
            @"engine": @"bubblepop", @"url": @"about:blank", @"width": @(width), @"height": @(height)}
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
        @"session": _scriptSession, @"ms": @(advance), @"full": @YES} html:@"" width:width height:height];
    _scriptWake = [turn[@"nextWake"] isKindOfClass:NSNumber.class] ? turn[@"nextWake"] : nil;
    if ([turn[@"clock"] isKindOfClass:NSNumber.class]) _scriptClock = [turn[@"clock"] unsignedLongLongValue];
    if ([turn[@"animated"] isKindOfClass:NSArray.class]) _animated = turn[@"animated"];
    if ([turn[@"commands"] isKindOfClass:NSArray.class]) _commands = turn[@"commands"];
}

- (void)drawFrame {
    CGSize bounds = self.bounds.size;
    if (!_host || !self.window || bounds.width < 1 || bounds.height < 1) return;
    uint32_t width = (uint32_t)bounds.width, height = (uint32_t)bounds.height;
    uint64_t time = bpk_view_elapsed(_host);
    [self updatePresentationAt:time width:width height:height];
    NSMutableDictionary *request = [@{@"cpu": @YES, @"nativeAnimation": @YES,
        @"animationTime": @(time), @"checks": @NO} mutableCopy];
    if (_animated) request[@"animated"] = _animated;
    if (_commands) request[@"commands"] = _commands;
    NSString *encoded = jsonString(request);
    if (!encoded) return;
    uint32_t length = 0;
    uint8_t *bytes = bpk_view_frame(_host, _document.UTF8String, encoded.UTF8String, width, height, &length);
    if (!bytes) return;
    NSData *packet = [[NSData alloc] initWithBytesNoCopy:bytes length:length
                                   deallocator:^(void *address, NSUInteger size) {
        (void)size;
        web_render_free(address);
    }];
    if (length < 12 || word(bytes, 0) != length) return;
    NSUInteger head = word(bytes, 1), sections = word(bytes, 2);
    if (sections > (length - 12) / 4) return;
    NSUInteger body = 12 + 4 * sections;
    if (head > length - body) return;
    id reply = [NSJSONSerialization JSONObjectWithData:
        [packet subdataWithRange:NSMakeRange(body, head)] options:0 error:NULL];
    if (![reply isKindOfClass:NSDictionary.class]) return;
    NSNumber *section = reply[@"pixelsSection"];
    if (![section isKindOfClass:NSNumber.class] || section.unsignedIntegerValue >= sections) {
        NSString *error = [reply[@"error"] isKindOfClass:NSString.class]
            ? reply[@"error"] : @"Engine returned no pixel section";
        if (![_reportedRenderError isEqualToString:error]) {
            NSLog(@"BubblePopView could not present a document frame: %@", error);
            _reportedRenderError = error;
        }
        return;
    }
    _reportedRenderError = nil;
    width = [reply[@"width"] unsignedIntValue];
    height = [reply[@"height"] unsignedIntValue];
    body += head;
    for (NSUInteger i = 0; i <= section.unsignedIntegerValue; i++) {
        NSUInteger count = word(bytes, 3 + i);
        if (count > length - body) return;
        if (i == section.unsignedIntegerValue) {
            if (!width || !height || count / 4 / width != height ||
                count != (NSUInteger)width * height * 4) return;
            NSData *pixels = [packet subdataWithRange:NSMakeRange(body, count)];
            CGDataProviderRef provider = CGDataProviderCreateWithCFData((__bridge CFDataRef)pixels);
            if (!provider) return;
            CGColorSpaceRef colour = CGColorSpaceCreateDeviceRGB();
            if (!colour) {
                CGDataProviderRelease(provider);
                return;
            }
            CGImageRef frame = CGImageCreate(width, height, 8, 32, 4 * (NSUInteger)width,
                colour, kCGImageAlphaLast | kCGBitmapByteOrder32Big,
                provider, NULL, false, kCGRenderingIntentDefault);
            if (frame) {
                _image.image = [UIImage imageWithCGImage:frame];
                CGImageRelease(frame);
                bpk_view_presented(_host);
            }
            CGColorSpaceRelease(colour);
            CGDataProviderRelease(provider);
            break;
        }
        NSUInteger padded = (count + 3) & ~(NSUInteger)3;
        if (padded > length - body) return;
        body += padded;
    }

    BOOL animating = [reply[@"nativeAnimation"] boolValue] || _scriptWake != nil;
    if (animating && !_displayLink) {
        _displayLink = [CADisplayLink displayLinkWithTarget:self selector:@selector(displayFrame:)];
        [_displayLink addToRunLoop:NSRunLoop.mainRunLoop forMode:NSRunLoopCommonModes];
    } else if (!animating) {
        [_displayLink invalidate];
        _displayLink = nil;
    }
}

- (void)displayFrame:(CADisplayLink *)link {
    (void)link;
    [self drawFrame];
}
@end
