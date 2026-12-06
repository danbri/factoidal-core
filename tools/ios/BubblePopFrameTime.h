// BubblePopFrameTime.h: the animation time of a frame of BubblePopView (request fields
// `animationTime` and `timelineMs`), in whole milliseconds since the first presented frame.
// Pure C with no Apple header, so that tools/ios/test_start_request.py compiles and runs it on Linux.
//
// All times in seconds are on one clock: CACurrentMediaTime (mach_absolute_time). The origin is
// taken once, at the first presented frame; before it the time is 0.
//
// Modes (launch argument -BubblePopFrameTime target|callback; default target):
// - target: the display link's targetTimestamp, the time at which the frame is shown, rounded to the
//   nearest millisecond. Work on the main thread before the callback does not change it, so the
//   steps of the animation time follow the display's ticks (skills/rendering-performance, device
//   check 5).
// - callback: the time at which the callback runs, truncated to whole milliseconds: the rule of
//   builds up to 13 (bpk_view_elapsed, Instant::elapsed().as_millis()). For comparison runs only.
// A text other than "target" or "callback" is refused and target is used.
// In both modes the time never goes back (the last time is a floor), and with no target in the
// future (a frame not drawn from a display link tick, after the tick's target) the callback time
// is used.
#ifndef BUBBLEPOP_FRAME_TIME_H
#define BUBBLEPOP_FRAME_TIME_H

#include <math.h>
#include <stdint.h>
#include <string.h>

enum { kBubblePopFrameTimeCallback = 0, kBubblePopFrameTimeTarget = 1 };

/// The mode from the launch argument text (NULL: no argument). *refused is 1 for a text that is not
/// "target" or "callback", else 0.
static inline int BubblePopFrameTimeMode(const char *text, int *refused) {
    int mode = kBubblePopFrameTimeTarget, bad = 0;
    if (text) {
        if (strcmp(text, "callback") == 0) mode = kBubblePopFrameTimeCallback;
        else if (strcmp(text, "target") != 0) bad = 1;
    }
    if (refused) *refused = bad;
    return mode;
}

static inline const char *BubblePopFrameTimeName(int mode) {
    return mode == kBubblePopFrameTimeCallback ? "callback" : "target";
}

/// Whole milliseconds from origin to t; 0 when there is no origin (origin <= 0) or t is before it.
static inline uint64_t BubblePopFrameTimeElapsedMs(double origin, double t, int roundNearest) {
    if (!(origin > 0) || !(t > origin)) return 0;
    double ms = (t - origin) * 1000.0;
    double whole = roundNearest ? floor(ms + 0.5) : floor(ms);
    return whole >= 18446744073709549568.0 ? UINT64_MAX : (uint64_t)whole;
}

/// The animation time of a frame. now: the time when the frame is made; target: the display link's
/// targetTimestamp of the last tick (0: none); last: the time of the frame before (the floor).
static inline uint64_t BubblePopFrameTimeMs(int mode, double origin, double now, double target,
                                            uint64_t last) {
    uint64_t ms = (mode == kBubblePopFrameTimeTarget && target > now)
        ? BubblePopFrameTimeElapsedMs(origin, target, 1)
        : BubblePopFrameTimeElapsedMs(origin, now, mode == kBubblePopFrameTimeTarget);
    return ms < last ? last : ms;
}

/// Page time is measured from the session's own start, including lazy starts
/// after a view has already displayed the document for a while.
static inline uint64_t BubblePopPageTimeMs(uint64_t viewTime, uint64_t startViewTime,
                                         uint64_t startClock) {
    uint64_t elapsed = viewTime > startViewTime ? viewTime - startViewTime : 0;
    return elapsed > UINT64_MAX - startClock ? UINT64_MAX : startClock + elapsed;
}

#endif
