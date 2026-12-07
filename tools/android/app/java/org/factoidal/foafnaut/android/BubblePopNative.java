package org.factoidal.foafnaut.android;

import android.view.Surface;

/** The JNI functions of libfoafnaut.so (tools/android/jni-host/src/lib.rs). Each one calls the
 *  shared view host (tools/ios/view-host) with the arguments of the iOS host. */
final class BubblePopNative {
    static { System.loadLibrary("foafnaut"); }

    private BubblePopNative() {}

    static native long create();
    static native void destroy(long view);
    static native int setFontDir(long view, String path);
    static native int setProfileDir(long view, String path);
    static native int setLayers(long view, int on);
    static native int setBundledName(long view, String name);
    static native String documentStart(long view, String html, String url, int width, int height,
                                       int zoomUnit, int stepsPerMs, int permitAudio);
    static native void invalidateSurface(long view);
    /** 1 presented, 2 same frame, 0 no drawable, negative on an error; plus 16 when something
     *  animates natively. */
    static native int render(long view, Surface surface, String html, String request,
                             int width, int height, double scale);
    static native String timing(long view);
}
