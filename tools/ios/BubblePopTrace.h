// The trace and snapshot options of BubblePopView (tools/ios/BubblePopView.m), in a header that
// needs Foundation only, so that tools/ios/test_trace_options.m can check them on a Mac with no
// UIKit and no engine. Tracking: https://github.com/danbri/factoidal-core/issues/1386 (stage 0).
#import <Foundation/Foundation.h>

/// The largest number of snapshot times, and the largest time (ms after the view's clock starts).
enum { kBubblePopSnapshotMaxTimes = 16 };
static const long long kBubblePopSnapshotMaxMs = 3600000;
/// The snapshot time without -BubblePopSnapshotAt (the single picture of builds 8 and 9).
static const long long kBubblePopSnapshotDefaultMs = 3000;

/// The times of -BubblePopSnapshotAt "MS,MS,...": integers 0 to kBubblePopSnapshotMaxMs, at most
/// kBubblePopSnapshotMaxTimes, answered sorted with duplicates removed. nil (and *error set) for
/// an empty text, a value that is not an integer, a value out of range or too many values.
static inline NSArray<NSNumber *> *BubblePopSnapshotTimes(NSString *text, NSString **error) {
    NSArray<NSString *> *parts = [text componentsSeparatedByString:@","];
    if (text.length == 0 || parts.count > kBubblePopSnapshotMaxTimes) {
        if (error) *error = text.length == 0 ? @"empty" : @"more than 16 times";
        return nil;
    }
    NSMutableOrderedSet<NSNumber *> *times = [NSMutableOrderedSet orderedSet];
    for (NSString *part in parts) {
        NSString *item = [part stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceCharacterSet];
        NSScanner *scanner = [NSScanner scannerWithString:item];
        long long value = 0;
        if (item.length == 0 || ![scanner scanLongLong:&value] || !scanner.isAtEnd) {
            if (error) *error = [NSString stringWithFormat:@"not an integer: \"%@\"", item];
            return nil;
        }
        if (value < 0 || value > kBubblePopSnapshotMaxMs) {
            if (error) *error = [NSString stringWithFormat:@"out of range 0 to 3600000: %lld", value];
            return nil;
        }
        [times addObject:@(value)];
    }
    return [times.array sortedArrayUsingSelector:@selector(compare:)];
}

/// One frame of -BubblePopTrace 1, in the record form that labs/demos/foafnaut/tools/
/// trace_to_perfetto.py reads: type "native-html-frame", t (ms since the view started, at the end
/// of the frame's work), frame (its number), totalMs (the whole tick: presentation turn, render
/// call, record), sessionMs (the render call: engine, decode, GPU encode and present). Fields for
/// the reader: turnMs (the presentation turn, 0 when none ran), pageClockMs (the timelineMs of the
/// frame), result (bpk_view_render: 1 presented, 2 compositeSame, 0 no drawable, below 0 an
/// error), scale.
static inline NSDictionary *BubblePopFrameTraceRecord(double t, unsigned long frame, double totalMs,
                                                      double sessionMs, double turnMs,
                                                      uint64_t pageClockMs, int32_t result,
                                                      double scale) {
    double (^round2)(double) = ^(double x) { return round(x * 100.0) / 100.0; };
    return @{@"type": @"native-html-frame", @"t": @(round2(t)), @"frame": @(frame),
             @"totalMs": @(round2(totalMs)), @"sessionMs": @(round2(sessionMs)),
             @"turnMs": @(round2(turnMs)), @"pageClockMs": @(pageClockMs), @"result": @(result),
             @"scale": @(scale)};
}
