package org.factoidal.foafnaut.android;

import android.app.Activity;
import android.app.ActivityManager;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.content.Intent;
import android.content.res.AssetManager;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.os.PowerManager;
import android.os.SystemClock;
import android.util.Log;
import android.view.Choreographer;
import android.view.Display;
import android.view.Gravity;
import android.view.SurfaceHolder;
import android.widget.FrameLayout;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;

/**
 * Foafnaut for Android (https://github.com/danbri/factoidal-core/issues/1495): the engine-drawn
 * browser (address bar, tabs, Settings: Lean chrome) with the bundled first page, on one
 * SurfaceView that the shared view host draws with Vulkan.
 *
 * This class passes facts (size, density, frame times, touches, keys, memory, power, thermal
 * state) and moves bytes; it makes no browser decision. The frame loop policy is the view host's
 * (frame_loop.rs): this class only asks for the next Choreographer frame while the last answer
 * has bit TICK_AGAIN, and stops otherwise, so a page at rest costs no CPU.
 *
 * Threads: every call into libfoafnaut.so runs on one render thread ("foafnaut-render", a
 * Looper thread with its own Choreographer and a 64 MiB stack). The main thread only posts to it
 * and never waits for it: a long engine call (25 s on the moto g06 on 2026-12-07) then cannot
 * stop input, the system dialogs or the surface callbacks. On 2026-12-07 every call ran on the
 * main thread, and Android showed "not responding" at start and after a return to the app
 * (issue 1495). Answers that change the views (the keyboard, a copy or share action) are posted
 * back to the main thread.
 *
 * Launch options (adb shell am start -n org.factoidal.foafnaut.android/.FoafnautActivity ...):
 *   --ei layers 0       the plain frame path (default 1: compositor layers, as on iOS)
 *   --ei browser 0      the bundled page with no browser chrome (default 1)
 *   --es tlsRoots webpki  the Mozilla roots in the app (default platform: the Android store)
 */
public final class FoafnautActivity extends Activity implements SurfaceHolder.Callback {
    private static final String TAG = "Foafnaut";
    /** The render thread's stack: the engine's Lean code recurses deeper than a Java thread's
     *  default stack of about 1 MiB allows; the main thread has 8 MiB. */
    private static final long RENDER_STACK_BYTES = 64L << 20;

    private PageView page;
    private final Handler main = new Handler(Looper.getMainLooper());
    private RenderThread renderThread;
    private Handler render;
    /** Written on the main thread, read on both. */
    private volatile double density = 1, displayHz = 60;
    private volatile boolean started;

    // Render thread only.
    private long host;
    private boolean surfaceReady, scheduled, resumed, keyboardShown;
    private int surfaceWidth, surfaceHeight;
    private long lastDeviceMs;
    private boolean memoryWarning;
    private final Choreographer.FrameCallback frame = this::doFrame;

    /** A Looper thread with a large stack. The main thread waits only for its Handler to exist
     *  (the thread start), never for work on it. */
    private static final class RenderThread extends Thread {
        private Handler handler;

        RenderThread() { super(null, null, "foafnaut-render", RENDER_STACK_BYTES); }

        @Override
        public void run() {
            Looper.prepare();
            synchronized (this) {
                handler = new Handler(Looper.myLooper());
                notifyAll();
            }
            Looper.loop();
        }

        synchronized Handler handler() {
            while (handler == null) {
                try { wait(); } catch (InterruptedException e) { Thread.currentThread().interrupt(); return null; }
            }
            return handler;
        }
    }

    /** One call into the library on the render thread; its answer bits go to take(). */
    interface Call { int run(long host); }

    @Override
    protected void onCreate(Bundle state) {
        super.onCreate(state);
        Intent intent = getIntent();
        int layers = intent.getIntExtra("layers", 1);
        int browser = intent.getIntExtra("browser", 1);
        String roots = intent.getStringExtra("tlsRoots");
        density = getResources().getDisplayMetrics().density;
        FrameLayout root = new FrameLayout(this);
        root.setBackgroundColor(0xff000000);
        page = new PageView(this);
        page.getHolder().addCallback(this);
        FrameLayout.LayoutParams fill = new FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT, FrameLayout.LayoutParams.MATCH_PARENT, Gravity.TOP);
        root.addView(page, fill);
        // Android 15 draws apps under the system bars (edge to edge): the page goes inside the
        // bars, as the iOS view goes inside the safe area.
        root.setOnApplyWindowInsetsListener((v, insets) -> {
            int top = insets.getSystemWindowInsetTop(), bottom = insets.getSystemWindowInsetBottom();
            int left = insets.getSystemWindowInsetLeft(), right = insets.getSystemWindowInsetRight();
            FrameLayout.LayoutParams p = (FrameLayout.LayoutParams) page.getLayoutParams();
            if (p.topMargin != top || p.bottomMargin != bottom || p.leftMargin != left || p.rightMargin != right) {
                p.setMargins(left, top, right, bottom);
                page.setLayoutParams(p);
            }
            return insets;
        });
        setContentView(root);
        renderThread = new RenderThread();
        renderThread.start();
        render = renderThread.handler();
        render.post(() -> start(roots, layers, browser));
    }

    /** Render thread: the fonts copy (18 MB on the first start) and the engine session. */
    private void start(String roots, int layers, int browser) {
        try {
            if (roots != null) BubblePopNative.setTlsRoots(roots);
            byte[] bytes = readAsset("FirstPage.html");
            String html = new String(bytes, StandardCharsets.UTF_8);
            File fonts = new File(getFilesDir(), "fonts");
            copyAssetDir(getAssets(), "fonts", fonts);
            String commit = "";
            try { commit = new String(readAsset("build-commit.txt"), StandardCharsets.UTF_8).trim(); }
            catch (IOException e) { /* a build with no commit file */ }
            Log.i(TAG, "{\"bubblepopPage\":{\"file\":\"FirstPage.html\",\"bytes\":" + bytes.length
                    + ",\"commit\":\"" + commit + "\",\"layers\":" + layers + ",\"browser\":" + browser
                    + ",\"thread\":\"" + Thread.currentThread().getName() + "\"}}");
            // The bundled page is ours, so its sound may start with no tap (CLAUDE.md,
            // 2026-12-03). The Android build has no sound output yet (record, stage 2b).
            // The bookmarks pod's access token (issue 1500): a file of the app's private storage,
            // not the Android Keystore (Risk.podTokenInPlainFile in Lean; Settings says so).
            String podToken = readPodToken();
            if (!podToken.isEmpty()) {
                BubblePopNative.setPodToken(podToken);
                Log.w(TAG, "{\"foafnautAndroid\":{\"podToken\":\"kept in a file of the app's private storage, not in the Android Keystore (risk podTokenInPlainFile, issue 1500)\"}}");
            }
            host = BubblePopNative.create(html, "", "first", fonts.getAbsolutePath(),
                    new File(getFilesDir(), "Foafnaut").getAbsolutePath(),
                    new File(getCodeCacheDir(), "gpu-pipelines").getAbsolutePath(), commit, browser, 1, layers);
            if (host == 0) throw new IOException("the engine session did not start");
            started = true;
            schedule();
        } catch (IOException e) {
            Log.e(TAG, "{\"foafnautAndroid\":{\"startError\":\"" + e.getMessage() + "\"}}");
        }
    }

    double density() { return density; }

    boolean started() { return started; }

    /** Main thread: posts one library call to the render thread and returns at once. */
    void send(Call call) {
        Handler r = render;
        if (r != null) r.post(() -> { if (host != 0) take(call.run(host)); });
    }

    @Override public void surfaceCreated(SurfaceHolder h) {}

    @Override
    public void surfaceChanged(SurfaceHolder h, int format, int w, int hgt) {
        density = getResources().getDisplayMetrics().density;
        android.view.Surface surface = h.getSurface();
        render.post(() -> {
            if (host == 0) return;
            BubblePopNative.setSurface(host, surface);
            surfaceReady = true;
            surfaceWidth = w;
            surfaceHeight = hgt;
            schedule();
        });
    }

    /** Returns at once. The render thread lets the window go when it is free; a frame that is
     *  being made then fails to present on the old window (an error answer, no crash: the library
     *  holds its own reference to the window), and the next surface gets a new wgpu surface on the
     *  same device, with its pipelines and layer textures kept (view host, replace_surface). */
    @Override
    public void surfaceDestroyed(SurfaceHolder h) {
        render.post(() -> {
            surfaceReady = false;
            if (host != 0) BubblePopNative.setSurface(host, null);
        });
    }

    @Override
    protected void onResume() {
        super.onResume();
        render.post(() -> { resumed = true; schedule(); });
    }

    @Override
    protected void onPause() {
        render.post(() -> resumed = false);
        super.onPause();
    }

    @Override
    public void onTrimMemory(int level) {
        super.onTrimMemory(level);
        if (level >= TRIM_MEMORY_RUNNING_LOW) {
            render.post(() -> {
                memoryWarning = true;
                lastDeviceMs = 0;
                schedule();
            });
        }
    }

    /** Render thread: takes the answer bits of the engine: the next frame, the keyboard, a host
     *  action. */
    private void take(int bits) {
        if ((bits & BubblePopNative.HOST_ACTION) != 0) {
            String action = BubblePopNative.hostAction(host);
            main.post(() -> hostAction(action));
        }
        boolean keyboard = (bits & BubblePopNative.KEYBOARD) != 0;
        if (keyboard != keyboardShown) {
            keyboardShown = keyboard;
            main.post(() -> page.showKeyboard(keyboard));
        }
        if ((bits & BubblePopNative.TICK_AGAIN) != 0) schedule();
    }

    /** Render thread. */
    private void schedule() {
        if (!scheduled && surfaceReady && resumed && host != 0) {
            scheduled = true;
            Choreographer.getInstance().postFrameCallback(frame);
        }
    }

    /** The time of the frame being made, for flings (now plus one display period). */
    double targetSeconds() {
        return SystemClock.uptimeMillis() / 1000.0 + 1.0 / displayHz;
    }

    /** Render thread: one display tick of the render thread's Choreographer. */
    private void doFrame(long frameTimeNanos) {
        scheduled = false;
        if (host == 0 || !surfaceReady || !resumed) return;
        sendDeviceFacts();
        double d = density;
        double now = frameTimeNanos / 1e9;
        int bits = BubblePopNative.tick(host, now, now + 1.0 / displayHz, surfaceWidth / d, surfaceHeight / d, d);
        take(bits);
    }

    /** Render thread: memory, power and thermal facts, at most once a second (frame_loop.rs
     *  bpk_loop_device). */
    private void sendDeviceFacts() {
        long ms = SystemClock.uptimeMillis();
        if (lastDeviceMs != 0 && ms - lastDeviceMs < 1000) return;
        lastDeviceMs = ms;
        ActivityManager am = (ActivityManager) getSystemService(Context.ACTIVITY_SERVICE);
        ActivityManager.MemoryInfo info = new ActivityManager.MemoryInfo();
        am.getMemoryInfo(info);
        PowerManager pm = (PowerManager) getSystemService(Context.POWER_SERVICE);
        int status = pm.getCurrentThermalStatus();
        String[] names = {"none", "light", "moderate", "severe", "critical", "emergency", "shutdown"};
        String name = status >= 0 && status < names.length ? names[status] : "unknown";
        // The engine's scale: 0 nominal, 1 fair, 2 serious, 3 critical (as iOS thermalState).
        int thermal = status <= PowerManager.THERMAL_STATUS_LIGHT ? 0
                : status == PowerManager.THERMAL_STATUS_MODERATE ? 1
                : status == PowerManager.THERMAL_STATUS_SEVERE ? 2 : 3;
        Display display = getWindowManager().getDefaultDisplay();
        if (display != null && display.getRefreshRate() > 1) displayHz = display.getRefreshRate();
        boolean warn = memoryWarning || info.lowMemory;
        memoryWarning = false;
        BubblePopNative.device(host, info.availMem, warn ? 1 : 0, pm.isPowerSaveMode() ? 1 : 0,
                thermal, name, displayHz);
    }

    /** The pod token file in the app's private storage (mode 0600 by the app sandbox). */
    private File podTokenFile() { return new File(new File(getFilesDir(), "Foafnaut"), "pod-token"); }

    private String readPodToken() {
        File f = podTokenFile();
        if (!f.isFile() || f.length() > 8192) return "";
        try { return new String(java.nio.file.Files.readAllBytes(f.toPath()), StandardCharsets.UTF_8).trim(); }
        catch (IOException e) { return ""; }
    }

    /** Main thread: saves the token ("" removes the file). The token is never logged. */
    private void writePodToken(String token) {
        File f = podTokenFile();
        try {
            if (token.isEmpty()) { f.delete(); return; }
            f.getParentFile().mkdirs();
            File tmp = new File(f.getParentFile(), "pod-token.tmp");
            java.nio.file.Files.write(tmp.toPath(), token.getBytes(StandardCharsets.UTF_8));
            tmp.setReadable(false, false); tmp.setReadable(true, true);
            if (!tmp.renameTo(f)) throw new IOException("rename failed");
            // No library call here (main thread): the view host already has the token from the
            // Settings form; the file gives it back at the next start (render thread, start()).
        } catch (IOException e) {
            Log.e(TAG, "{\"foafnautAndroid\":{\"podToken\":\"not saved\"}}");
        }
    }

    /** Main thread: the platform part of a row of the engine's touch menu (Lean chose the row
     *  and the text). */
    private void hostAction(String action) {
        if (action == null || action.isEmpty()) return;
        try {
            org.json.JSONObject o = new org.json.JSONObject(action);
            if (o.has("copy")) {
                ClipboardManager cb = (ClipboardManager) getSystemService(Context.CLIPBOARD_SERVICE);
                cb.setPrimaryClip(ClipData.newPlainText("Foafnaut", o.getString("copy")));
            } else if (o.has("podToken")) {
                // Lean chose the store (WebPod.tokenStore): "file" on Android.
                if ("file".equals(o.optString("store"))) writePodToken(o.getString("podToken"));
                else Log.e(TAG, "{\"foafnautAndroid\":{\"podToken\":\"no store\"}}");
            } else if (o.has("share")) {
                Intent send = new Intent(Intent.ACTION_SEND);
                send.setType("text/plain");
                send.putExtra(Intent.EXTRA_TEXT, o.getString("share"));
                startActivity(Intent.createChooser(send, null));
            }
        } catch (org.json.JSONException e) {
            Log.e(TAG, "{\"foafnautAndroid\":{\"hostAction\":\"unreadable\"}}");
        }
    }

    @Override
    protected void onDestroy() {
        started = false;
        render.post(() -> {
            if (host != 0) BubblePopNative.destroy(host);
            host = 0;
            Looper looper = Looper.myLooper();
            if (looper != null) looper.quitSafely();
        });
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
