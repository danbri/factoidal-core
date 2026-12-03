// The script session start request of BubblePopView (tools/ios/BubblePopView.m), in a header
// that needs Foundation only, so that tools/ios/test_start_request.m can check it on a Mac with
// no UIKit and no engine.
#import <Foundation/Foundation.h>

/// The `scriptSession` `start` request for the document at `url` (the page's URL; a test app
/// with an inline page gives about:blank), a viewport of `width` x `height` device pixels at
/// `zoomUnit` (scale * 100), and `stepsPerMs` BubblePopJS steps per ms of page clock.
///
/// `permitAudio`: the request has `dangerouslyPermitAudio: true` (Risk.audioWithoutActivation:
/// a real-time AudioContext starts with no user activation). Owner, 2026-12-03, verbatim: "we
/// are in an app not a browser showing untrusted web content and it is our browser engine, so
/// we can suspend the rule about needing a touch or click before audio engages." That permit is
/// for a bundled page of our own app only, so the app sets it for that page; without it the
/// field is absent and the autoplay rule holds.
static inline NSDictionary *BubblePopStartRequest(NSString *url, uint32_t width, uint32_t height,
                                                 uint32_t zoomUnit, NSUInteger stepsPerMs,
                                                 BOOL permitAudio) {
    NSMutableDictionary *start = [@{@"op": @"scriptSession", @"action": @"start",
        @"engine": @"bubblepop", @"url": url.length ? url : @"about:blank",
        @"width": @(width), @"height": @(height), @"zoomUnit": @(zoomUnit),
        @"instructionsPerMs": @(stepsPerMs)} mutableCopy];
    if (permitAudio) start[@"dangerouslyPermitAudio"] = @YES;
    return start;
}
