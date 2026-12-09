package org.factoidal.foafnaut.android;

import android.view.Surface;

/** The JNI functions of libfoafnaut.so (tools/android/jni-host/src/lib.rs). Each one calls the
 *  shared view host (tools/ios/view-host): its frame loop (frame_loop.rs, bpk_loop_*) and its
 *  view functions (bpk_view_*). This class and the activity pass facts and move bytes only. */
final class BubblePopNative {
    static { System.loadLibrary("foafnaut"); }

    private BubblePopNative() {}

    /** The answer bits of tick and of the input functions (frame_loop.rs). */
    static final int TICK_AGAIN = 1, PRESENTED = 2, SKIPPED = 4, KEYBOARD = 8, HOST_ACTION = 16;
    /** Touch kinds (BubblePopTouch.h). */
    static final int TOUCH_DOWN = 2, TOUCH_MOVE = 3, TOUCH_UP = 4, TOUCH_CANCEL = 14;
    /** Key kinds of bpk_view_input: one typed code point, or a key down with a USB HID usage. */
    static final int KEY_TEXT = 9, KEY_DOWN = 16;
    static final int HID_RETURN = 0x28, HID_BACKSPACE = 0x2A, HID_ESCAPE = 0x29,
            HID_RIGHT = 0x4F, HID_LEFT = 0x50, HID_V = 0x19;
    /** Modifier bits of a key fact: bit 1 is Command (browser_host.rs page_key). */
    static final int FLAG_COMMAND = 2;

    static native int setTlsRoots(String name);
    /** The bookmarks pod's access token from the app's private file (never logged). */
    static native int setPodToken(String token);
    static native long create(String html, String url, String bundledName, String fontDir,
                              String profileDir, String gpuCacheDir, String buildCommit,
                              int browser, int permitAudio,
                              int layers);
    /** The folder of the offline page (Particle Rex, copied from the APK assets; issue 1473),
     *  after create. Answers 1 (set), 0 (no index.html) or -1 (bpk_view_set_offline_page). */
    static native int setOfflinePage(long host, String path);
    static native void destroy(long host);
    static native void setSurface(long host, Surface surface);
    static native int tick(long host, double now, double target, double widthDp, double heightDp,
                           double density);
    static native int touch(long host, int kind, double xDp, double yDp, double seconds);
    static native int pan(long host, int state, double dyDp, double velocityDpPerMs, double now);
    static native int key(long host, int kind, int key, int flags);
    /** The end of a pinch (issue 1568): the scale of the gesture and the fingers' centre in dp
     *  from the top of the view. The engine saves the site's text size; a change draws one frame. */
    static native int pinch(long host, double factor, double focusYDp);
    /** The limits of the pinch scale that the engine gave for the page, in thousandths:
     *  (smallest << 32) | largest. */
    static native long pinchLimits();
    /** The last pinch end that the library has taken: (sequence << 1) | 1 when the size changed. */
    static native long pinchDone();
    /** Configuration.fontScale, a fact for the engine's text size (WebSelection.osTextPercent). */
    static native void setFontScale(double scale);
    static native int longPress(long host, double xDp, double yDp);
    /** The clipboard's text for a {"paste":MODE} host action (issue 1518). */
    static native int paste(long host, String mode, String text);
    static native void device(long host, long memoryAvailable, int memoryWarning, int lowPower,
                              int thermal, String thermalName, double displayHz);
    static native String hostAction(long host);
    /** Seconds from now (the clock of tick) to the time at which the stopped loop must tick again
     *  for a pod sync, a feed fetch or a retry, or -1 for none (issue 1500). */
    static native double nextWake(long host, double now);
    /** The kernel thread id of the engine thread (0 before the first engine call). */
    static native int engineTid();
}
