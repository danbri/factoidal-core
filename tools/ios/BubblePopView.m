#import "BubblePopView.h"

typedef struct ViewHost ViewHost;
extern ViewHost *bpk_view_create(void);
extern void bpk_view_destroy(ViewHost *);
extern void bpk_view_presented(ViewHost *);
extern uint8_t *bpk_view_frame(const ViewHost *, const char *, uint32_t, uint32_t, uint32_t *);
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

- (void)drawFrame {
    CGSize bounds = self.bounds.size;
    if (!_host || !self.window || bounds.width < 1 || bounds.height < 1) return;
    uint32_t width = (uint32_t)bounds.width, height = (uint32_t)bounds.height;
    uint32_t length = 0;
    uint8_t *bytes = bpk_view_frame(_host, _document.UTF8String, width, height, &length);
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
    if (![section isKindOfClass:NSNumber.class] || section.unsignedIntegerValue >= sections) return;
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

    BOOL animating = [reply[@"nativeAnimation"] boolValue];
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
