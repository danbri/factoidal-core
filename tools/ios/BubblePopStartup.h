// BubblePopStartup.h: the start line of the BubblePopView app, from process start to the first
// presented frame, split by phase. Pure C with no Apple header, so that
// tools/ios/test_start_request.py compiles and runs it on Linux.
//
// Marks are times in seconds on one clock (CACurrentMediaTime on the phone); 0 means "not
// reached". The process start comes from the kernel (sysctl KERN_PROC_PID, p_starttime, a wall
// clock time) and is moved to the same clock with one pair of readings (wall now, media now), so
// the time before main counts. The host sets the marks (BubblePopStartupMark in BubblePopView.m;
// Probe.m sets main and pageRead) and prints the line once, at the first display tick at or after
// the first submit, or at once when no display link runs:
//
// {"bubblepopStart":{"beforeMain":ms,"mainToPageRead":ms,"pageReadToView":ms,"audioSession":ms,
//   "engineStart":ms,
//   "toFirstDraw":ms,"sessionStart":ms,"firstTurn":ms,"toRenderCall":ms,"renderCall":ms,
//   "toPresented":ms,"totalMs":ms,"firstRender":{"engine":ms,...,"present":ms},"missing":[..]}}
//
// A phase whose start or end mark is missing, or whose end is before its start, is null, and the
// missing marks are named. "toPresented" ends at the first display tick at or after the submit:
// the earliest time at which the frame can be on the display, not a presented handler of the
// drawable. "renderCall" is the engine frame call and the GPU encode and submit; "firstRender"
// splits it (bpk_view_timing stages of that call); its "outsideStages" is renderCall less the
// stages: on the first call the GPU device creation (gpu::Gpu::from_surface), which no stage
// times (issue 1398). "audioSession" is the AVAudioSession category
// and activation of the first view (prepareAudio), on the main thread; "engineStart" is the view
// host creation (bpk_view_create) and the reading of the launch options.
#ifndef BUBBLEPOP_STARTUP_H
#define BUBBLEPOP_STARTUP_H

#include <stddef.h>
#include <stdio.h>

enum {
    kStartupProcess, kStartupMain, kStartupPageRead, kStartupViewCreate, kStartupAudioReady,
    kStartupEngineReady,
    kStartupFirstDraw, kStartupSessionStarted, kStartupFirstTurnDone, kStartupRenderCall,
    kStartupSubmitted, kStartupPresented, kStartupMarks
};
enum { kStartupPhases = kStartupMarks - 1, kStartupSplit = 8 };

/// Phase i runs from mark i to mark i + 1.
static const char *const kStartupPhaseNames[kStartupPhases] = {
    "beforeMain", "mainToPageRead", "pageReadToView", "audioSession", "engineStart", "toFirstDraw",
    "sessionStart", "firstTurn", "toRenderCall", "renderCall", "toPresented"};
static const char *const kStartupMarkNames[kStartupMarks] = {
    "process", "main", "pageRead", "viewCreate", "audioReady", "engineReady", "firstDraw", "sessionStarted",
    "firstTurnDone", "renderCall", "submitted", "presented"};
/// The bpk_view_timing stages, in order.
static const char *const kStartupSplitNames[kStartupSplit] = {
    "engine", "decode", "plan", "upload", "acquire", "encode", "submit", "present"};

/// The marks of this process (defined in BubblePopView.m, or by a test).
extern double BubblePopStartupMarks[kStartupMarks];
/// Sets mark `which` to the time of now, once (defined in BubblePopView.m).
void BubblePopStartupMark(int which);

/// The process start on the media clock: mediaNow - (wallNow - processWall); 0 when processWall is
/// not known (<= 0) or is after wallNow.
static inline double BubblePopStartupProcessMedia(double processWall, double wallNow, double mediaNow) {
    if (!(processWall > 0) || processWall > wallNow) return 0;
    return mediaNow - (wallNow - processWall);
}

/// Milliseconds of phase i, or -1 when it is not known (a mark missing, or end before start).
static inline double BubblePopStartupPhaseMs(const double *marks, int i) {
    double a = marks[i], b = marks[i + 1];
    if (!(a > 0) || !(b > 0) || b < a) return -1;
    return (b - a) * 1000.0;
}

/// Writes the start line (no newline) into buf. split: the first render's stages (NULL: none).
/// Returns the length that snprintf reports; the line is complete only when it is < size.
static inline int BubblePopStartupLine(const double *marks, const double *split, char *buf, size_t size) {
    size_t used = 0;
#define BPS_PUT(...) do { int w_ = snprintf(buf + (used < size ? used : size), \
        used < size ? size - used : 0, __VA_ARGS__); if (w_ > 0) used += (size_t)w_; } while (0)
    BPS_PUT("{\"bubblepopStart\":{");
    for (int i = 0; i < kStartupPhases; i++) {
        double ms = BubblePopStartupPhaseMs(marks, i);
        if (ms < 0) BPS_PUT("\"%s\":null,", kStartupPhaseNames[i]);
        else BPS_PUT("\"%s\":%.1f,", kStartupPhaseNames[i], ms);
    }
    double first = marks[kStartupProcess] > 0 ? marks[kStartupProcess] : marks[kStartupMain];
    double last = marks[kStartupPresented] > 0 ? marks[kStartupPresented] : marks[kStartupSubmitted];
    if (first > 0 && last >= first) BPS_PUT("\"totalMs\":%.1f,", (last - first) * 1000.0);
    else BPS_PUT("\"totalMs\":null,");
    BPS_PUT("\"totalFrom\":\"%s\",", marks[kStartupProcess] > 0 ? "process" : "main");
    if (split) {
        BPS_PUT("\"firstRender\":{");
        double staged = 0;
        for (int i = 0; i < kStartupSplit; i++) {
            BPS_PUT("\"%s\":%.2f,", kStartupSplitNames[i], split[i]);
            staged += split[i];
        }
        // The part of renderCall in no stage: on the first call, the GPU instance, surface,
        // adapter and device (gpu::Gpu::from_surface in the view host) and the request rewrite.
        double call = BubblePopStartupPhaseMs(marks, kStartupRenderCall);
        if (call >= 0) BPS_PUT("\"outsideStages\":%.2f", call - staged);
        else BPS_PUT("\"outsideStages\":null");
        BPS_PUT("},");
    }
    BPS_PUT("\"missing\":[");
    int n = 0;
    for (int i = 0; i < kStartupMarks; i++)
        if (!(marks[i] > 0)) BPS_PUT("%s\"%s\"", n++ ? "," : "", kStartupMarkNames[i]);
    BPS_PUT("]}}");
#undef BPS_PUT
    return (int)used;
}

#endif
