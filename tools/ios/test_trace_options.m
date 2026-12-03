// Test of the trace and snapshot options of BubblePopView (BubblePopTrace.h). Needs Foundation
// only; runs on a Mac:
//   clang -fobjc-arc -framework Foundation tools/ios/test_trace_options.m -o OUT && OUT [RECORD_FILE]
// With RECORD_FILE, it writes one frame record there (JSON) for test_trace_options.py, which feeds
// it to trace_to_perfetto.py. Prints one line per check and "N pass, M fail (out of T)"; exit 1
// when a check fails.
#import <Foundation/Foundation.h>
#import "BubblePopTrace.h"

static int passed, failed;

static void check(const char *what, BOOL ok) {
    printf("%s %s\n", ok ? "PASS" : "FAIL", what);
    if (ok) passed++; else failed++;
}

int main(int argc, char **argv) {
    @autoreleasepool {
        NSString *error = nil;
        check("one time", [BubblePopSnapshotTimes(@"3000", &error) isEqualToArray:@[@3000]]);
        check("sorted, duplicates removed, spaces allowed",
              [BubblePopSnapshotTimes(@"5000, 1500,5000,0", &error) isEqualToArray:@[@0, @1500, @5000]]);
        check("the largest time", [BubblePopSnapshotTimes(@"3600000", &error) isEqualToArray:@[@3600000]]);
        error = nil;
        check("empty is refused", BubblePopSnapshotTimes(@"", &error) == nil && error.length > 0);
        error = nil;
        check("a text is refused", BubblePopSnapshotTimes(@"3s", &error) == nil && [error hasPrefix:@"not an integer"]);
        error = nil;
        check("a fraction is refused", BubblePopSnapshotTimes(@"1.5", &error) == nil && error.length > 0);
        error = nil;
        check("an empty item is refused", BubblePopSnapshotTimes(@"1000,,2000", &error) == nil && error.length > 0);
        error = nil;
        check("a negative time is refused", BubblePopSnapshotTimes(@"-1", &error) == nil && [error hasPrefix:@"out of range"]);
        error = nil;
        check("above one hour is refused", BubblePopSnapshotTimes(@"3600001", &error) == nil && [error hasPrefix:@"out of range"]);
        NSMutableArray *many = [NSMutableArray array];
        for (int i = 0; i < 17; i++) [many addObject:[NSString stringWithFormat:@"%d", i * 100]];
        error = nil;
        check("17 times are refused", BubblePopSnapshotTimes([many componentsJoinedByString:@","], &error) == nil);
        [many removeLastObject];
        check("16 times are taken", BubblePopSnapshotTimes([many componentsJoinedByString:@","], &error).count == 16);

        NSDictionary *record = BubblePopFrameTraceRecord(1234.5678, 7, 12.345, 9.876, 1.5, 4021, 1, 3.0);
        check("record type native-html-frame", [record[@"type"] isEqual:@"native-html-frame"]);
        check("record times rounded to 0.01 ms", [record[@"t"] isEqual:@1234.57] && [record[@"totalMs"] isEqual:@12.35]);
        check("record fields", [record[@"frame"] isEqual:@7] && [record[@"sessionMs"] isEqual:@9.88] &&
              [record[@"turnMs"] isEqual:@1.5] && [record[@"pageClockMs"] isEqual:@4021] &&
              [record[@"result"] isEqual:@1] && [record[@"scale"] isEqual:@3.0]);
        check("record is JSON", [NSJSONSerialization isValidJSONObject:record]);
        if (argc > 1) {
            NSData *json = [NSJSONSerialization dataWithJSONObject:record options:0 error:NULL];
            check("record written", [json writeToFile:@(argv[1]) atomically:YES]);
        }
    }
    printf("%d pass, %d fail (out of %d)\n", passed, failed, passed + failed);
    return failed == 0 ? 0 : 1;
}
