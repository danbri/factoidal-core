// Test of the script session start request of BubblePopView (BubblePopStart.h). Needs
// Foundation only; runs on a Mac:
//   clang -fobjc-arc -framework Foundation tools/ios/test_start_request.m -o OUT && OUT
// Prints one line per check and "N pass, M fail (out of T)"; exit 1 when a check fails.
#import <Foundation/Foundation.h>
#import "BubblePopStart.h"

static int passed, failed;

static void check(const char *what, BOOL ok) {
    printf("%s %s\n", ok ? "PASS" : "FAIL", what);
    if (ok) passed++; else failed++;
}

int main(void) {
    @autoreleasepool {
        NSDictionary *plain = BubblePopStartRequest(@"about:blank", 390, 844, 300, 7000, NO);
        check("permit NO: no dangerouslyPermitAudio field (the autoplay rule holds)",
              plain[@"dangerouslyPermitAudio"] == nil);
        NSDictionary *permit = BubblePopStartRequest(@"about:blank", 390, 844, 300, 7000, YES);
        check("permit YES: dangerouslyPermitAudio is true",
              [permit[@"dangerouslyPermitAudio"] isEqual:@YES]);
        NSMutableDictionary *rest = [permit mutableCopy];
        [rest removeObjectForKey:@"dangerouslyPermitAudio"];
        check("permit changes no other field", [rest isEqualToDictionary:plain]);
        check("op, action and engine",
              [plain[@"op"] isEqual:@"scriptSession"] && [plain[@"action"] isEqual:@"start"] &&
              [plain[@"engine"] isEqual:@"bubblepop"]);
        check("viewport, zoom unit and steps per ms",
              [plain[@"width"] isEqual:@390] && [plain[@"height"] isEqual:@844] &&
              [plain[@"zoomUnit"] isEqual:@300] && [plain[@"instructionsPerMs"] isEqual:@7000]);
        check("url about:blank for an inline page", [plain[@"url"] isEqual:@"about:blank"]);
        NSDictionary *real = BubblePopStartRequest(@"https://example.org/a.html", 390, 844, 300, 7000, NO);
        check("url: the document URL is sent", [real[@"url"] isEqual:@"https://example.org/a.html"]);
        check("url nil or empty: about:blank",
              [BubblePopStartRequest(nil, 1, 1, 100, 1, NO)[@"url"] isEqual:@"about:blank"] &&
              [BubblePopStartRequest(@"", 1, 1, 100, 1, NO)[@"url"] isEqual:@"about:blank"]);
        check("the request is JSON", [NSJSONSerialization isValidJSONObject:permit]);
    }
    printf("%d pass, %d fail (out of %d)\n", passed, failed, passed + failed);
    return failed ? 1 : 0;
}
