// BubblePopDisplay.h: the display rate that the frame loop asks for (CADisplayLink
// preferredFrameRateRange, preferred value), chosen from the launch argument -BubblePopDisplayHz N.
// Pure C with no Apple header, so that tools/ios/test_start_request.py compiles and runs it on Linux.
//
// Allowed values: 60, 80, 90 and 120 Hz. With no argument the rate is kBubblePopDisplayHzDefault
// (60): the owner's target is 60 to 90 Hz, and heat and battery matter on a phone. Any other value
// (a number not in the list, or text, which NSUserDefaults reads as 0) is refused: the default is
// used and the start line says "refused". A rate above 60 Hz on a ProMotion iPhone also needs
// CADisableMinimumFrameDurationOnPhone in tools/ios/signing/Info.plist.
#ifndef BUBBLEPOP_DISPLAY_H
#define BUBBLEPOP_DISPLAY_H

enum { kBubblePopDisplayHzDefault = 60 };

/// 1 when hz is one of the allowed rates (60, 80, 90, 120), else 0.
static inline int BubblePopDisplayHzAllowed(long hz) {
    return hz == 60 || hz == 80 || hz == 90 || hz == 120;
}

/// The rate to use. present: the launch argument is given; requested: its value as an integer.
/// *refused is set to 1 when the argument is given and not allowed, else 0.
static inline int BubblePopDisplayHzUsed(long requested, int present, int *refused) {
    int bad = present && !BubblePopDisplayHzAllowed(requested);
    if (refused) *refused = bad;
    return present && !bad ? (int)requested : kBubblePopDisplayHzDefault;
}

#endif
