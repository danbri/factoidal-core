package org.factoidal.foafnaut.android;

import android.app.Activity;
import android.content.res.AssetManager;
import android.os.Bundle;
import android.os.SystemClock;
import android.util.Log;
import android.view.Choreographer;
import android.view.SurfaceHolder;
import android.view.SurfaceView;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;

/**
 * Stage 2 of https://github.com/danbri/factoidal-core/issues/1495: one SurfaceView that shows the
 * bundled first page (assets/FirstPage.html), drawn by the shared view host on Vulkan.
 *
 * This class passes facts (size, density, the frame time) and moves bytes; it makes no browser
 * decision. The render request has the fields of the iOS host (tools/ios/BubblePopView.m, the
 * request of bpk_view_render). Not on Android yet, each a part of stage 2 of the issue: script
 * turns, touch, the skip rule (no engine call when nothing changes), the scale rule, sound
 * (AAudio), and the frame records of BubblePopView. The plan is to move that frame-loop policy
 * from BubblePopView.m into the shared Rust view host, so that both hosts use one copy.
 */
public final class FoafnautActivity extends Activity
        implements SurfaceHolder.Callback, Choreographer.FrameCallback {
    private static final String TAG = "Foafnaut";
    private static final int STEPS_PER_MS = 7000;   // kBubblePopStepsPerMs of the iOS host

    private long view;
    private String html;
    private SurfaceHolder holder;
    private int width, height;
    private boolean started, running, animating = true;
    private long startNanos;
    private int frames;

    @Override
    protected void onCreate(Bundle state) {
        super.onCreate(state);
        SurfaceView surface = new SurfaceView(this);
        surface.getHolder().addCallback(this);
        setContentView(surface);
        try {
            html = new String(readAsset("FirstPage.html"), StandardCharsets.UTF_8);
            File fonts = new File(getFilesDir(), "fonts");
            copyAssetDir(getAssets(), "fonts", fonts);
            view = BubblePopNative.create();
            if (view == 0) throw new IOException("bpk_view_create gave no view");
            BubblePopNative.setFontDir(view, fonts.getAbsolutePath());
            BubblePopNative.setProfileDir(view, new File(getFilesDir(), "Foafnaut").getAbsolutePath());
            BubblePopNative.setBundledName(view, "ident");
        } catch (IOException e) {
            Log.e(TAG, "{\"foafnautAndroid\":{\"startError\":\"" + e.getMessage() + "\"}}");
        }
        startNanos = System.nanoTime();
    }

    @Override public void surfaceCreated(SurfaceHolder h) { holder = h; }

    @Override
    public void surfaceChanged(SurfaceHolder h, int format, int w, int hgt) {
        holder = h;
        width = w;
        height = hgt;
        if (view != 0) BubblePopNative.invalidateSurface(view);
        schedule();
    }

    @Override
    public void surfaceDestroyed(SurfaceHolder h) {
        running = false;
        holder = null;
        if (view != 0) BubblePopNative.invalidateSurface(view);
    }

    private void schedule() {
        if (!running && holder != null && view != 0) {
            running = true;
            Choreographer.getInstance().postFrameCallback(this);
        }
    }

    @Override
    public void doFrame(long frameTimeNanos) {
        running = false;
        if (holder == null || view == 0 || width < 1 || height < 1) return;
        float density = getResources().getDisplayMetrics().density;
        int zoomUnit = Math.round(density * 100f);
        if (!started) {
            started = true;
            String start = BubblePopNative.documentStart(view, html, "", width, height, zoomUnit,
                    STEPS_PER_MS, 1);
            Log.i(TAG, "{\"foafnautAndroid\":{\"documentStartBytes\":" + start.length() + "}}");
        }
        long ms = (frameTimeNanos - startNanos) / 1000000L;
        String request = "{\"cpu\":false,\"nativeAnimation\":true,\"layoutSections\":true,"
                + "\"animationTime\":" + ms + ",\"checks\":false,\"zoomUnit\":" + zoomUnit + "}";
        long t0 = SystemClock.elapsedRealtimeNanos();
        int code = BubblePopNative.render(view, holder.getSurface(), html, request, width, height, density);
        double renderMs = (SystemClock.elapsedRealtimeNanos() - t0) / 1e6;
        animating = (code & 16) != 0;
        int result = code & ~16;
        if (result == 1) frames++;
        if (frames <= 3 || frames % 60 == 0 || result < 0) {
            Log.i(TAG, "{\"foafnautAndroidFrame\":{\"result\":" + result + ",\"frames\":" + frames
                    + ",\"renderMs\":" + renderMs + ",\"width\":" + width + ",\"height\":" + height
                    + ",\"zoomUnit\":" + zoomUnit + ",\"timing\":" + BubblePopNative.timing(view) + "}}");
        }
        if (animating || result == 0) schedule();
    }

    @Override
    protected void onDestroy() {
        if (view != 0) BubblePopNative.destroy(view);
        view = 0;
        super.onDestroy();
    }

    private byte[] readAsset(String name) throws IOException {
        try (InputStream in = getAssets().open(name)) { return readAll(in); }
    }

    private static byte[] readAll(InputStream in) throws IOException {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        byte[] buf = new byte[65536];
        for (int n; (n = in.read(buf)) > 0; ) out.write(buf, 0, n);
        return out.toByteArray();
    }

    /** The view host reads fonts from a directory (and checks each file's SHA-256), so the
     *  fonts in the APK assets are copied to the app's files directory once. */
    private static void copyAssetDir(AssetManager assets, String from, File to) throws IOException {
        String[] names = assets.list(from);
        if (names == null || names.length == 0) {
            if (to.exists()) return;
            to.getParentFile().mkdirs();
            try (InputStream in = assets.open(from); FileOutputStream out = new FileOutputStream(to)) {
                out.write(readAll(in));
            }
            return;
        }
        to.mkdirs();
        for (String n : names) copyAssetDir(assets, from + "/" + n, new File(to, n));
    }
}
