// Foundation-only check of the native touch wire used by BubblePopView.
#import "BubblePopTouch.h"
#include <stdio.h>
#include <stdlib.h>

static int passed, failed;

static void check(const char *what, BOOL ok) {
    printf("%s %s\n", ok ? "PASS" : "FAIL", what);
    if (ok) passed++; else failed++;
}

int main(void) {
    @autoreleasepool {
        NSTimeInterval timestamp = 53330.798297123452;
        NSDictionary *down = BubblePopTouchInput(BubblePopTouchDown, 10.25, 20.5, timestamp, NO);
        NSDictionary *move = @{@"type": @"pointerMove", @"x": @10, @"y": @21, @"origin": @"viewport"};
        NSArray *downActions = @[@{@"type": @"pointer", @"id": @"touch1",
            @"parameters": @{@"pointerType": @"touch"},
            @"actions": @[move, @{@"type": @"pointerDown", @"button": @0}]}];
        check("down carries the ordered touch move and press", [down[@"actions"] isEqual:downActions]);
        check("down retains UIKit coordinates and timestamp",
            [down[@"kind"] isEqual:@2] && [down[@"flags"] isEqual:@0] &&
            [down[@"x"] isEqual:@10.25] && [down[@"y"] isEqual:@20.5] &&
            strtod([down[@"timestamp"] UTF8String], NULL) == timestamp);

        NSDictionary *up = BubblePopTouchInput(BubblePopTouchUp, 10.25, 20.5, timestamp, YES);
        check("up carries the move followed by release and the scripted flag",
            [up[@"kind"] isEqual:@4] &&
            [up[@"actions"][0][@"actions"] isEqual:@[move, @{@"type": @"pointerUp", @"button": @0}]] &&
            [up[@"scripted"] boolValue]);
        NSDictionary *moved = BubblePopTouchInput(BubblePopTouchMove, 10.25, 20.5, timestamp, NO);
        check("move carries a single move action", [moved[@"kind"] isEqual:@3] &&
            [moved[@"actions"][0][@"actions"] isEqual:@[move]]);
        NSDictionary *cancel = BubblePopTouchInput(BubblePopTouchCancel, 11, 22, timestamp, NO);
        check("cancel carries just pointerCancel", [cancel[@"kind"] isEqual:@14] &&
            [cancel[@"actions"][0][@"actions"] isEqual:@[@{@"type": @"pointerCancel"}]]);
        check("the first-frame envelope is JSON", [NSJSONSerialization isValidJSONObject:@{@"event": cancel}]);
    }
    printf("%d pass, %d fail (out of %d)\n", passed, failed, passed + failed);
    return failed ? 1 : 0;
}
