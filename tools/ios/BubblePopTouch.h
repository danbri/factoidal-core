#import <Foundation/Foundation.h>
#include <math.h>
#include <stdint.h>

// The event kinds understood by the shared first-frame envelope. The pointer
// source and every step are touch actions in UIKit points (CSS pixels).
typedef NS_ENUM(uint32_t, BubblePopTouchKind) {
    BubblePopTouchDown = 2,
    BubblePopTouchMove = 3,
    BubblePopTouchUp = 4,
    BubblePopTouchCancel = 14,
};

static inline NSDictionary *BubblePopTouchInput(BubblePopTouchKind kind, double x, double y,
                                               NSTimeInterval timestamp, BOOL scripted) {
    NSString *phase;
    NSArray *steps;
    if (kind == BubblePopTouchCancel) {
        phase = @"cancel";
        // Cancellation uses the last engine position without a final move or release.
        steps = @[@{@"type": @"pointerCancel"}];
    } else {
        NSDictionary *move = @{@"type": @"pointerMove", @"x": @(lround(x)),
            @"y": @(lround(y)), @"origin": @"viewport"};
        switch (kind) {
            case BubblePopTouchDown:
                phase = @"down";
                steps = @[move, @{@"type": @"pointerDown", @"button": @0}];
                break;
            case BubblePopTouchUp:
                phase = @"up";
                steps = @[move, @{@"type": @"pointerUp", @"button": @0}];
                break;
            case BubblePopTouchMove:
                phase = @"move";
                steps = @[move];
                break;
            default:
                return nil;
        }
    }
    return @{@"kind": @(kind), @"flags": @0, @"phase": phase, @"x": @(x), @"y": @(y),
        // A round-trip decimal spelling keeps the double's precision through the queue.
        @"timestamp": [NSString stringWithFormat:@"%.17g", timestamp], @"scripted": @(scripted),
        @"actions": @[@{@"type": @"pointer", @"id": @"touch1",
            @"parameters": @{@"pointerType": @"touch"}, @"actions": steps}]};
}
