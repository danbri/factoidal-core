package org.factoidal.foafnaut.android;

import android.app.Activity;
import android.app.ActivityManager;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.content.Intent;
import android.content.res.AssetManager;
import android.media.AudioManager;
import android.os.Build;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.os.PerformanceHintManager;
import android.os.PowerManager;
import android.os.Process;
import android.os.SystemClock;
import android.util.Log;
import android.view.Choreographer;
import android.view.Display;
import android.view.Gravity;
import android.view.SurfaceHolder;
import android.widget.Button;
import android.widget.FrameLayout;
import android.widget.TextView;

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
    /** "Foafnaut: starting" over the black surface until the first presented frame (a state
     *  label: the first start compiled pipelines for 24 s on the moto g06, 2026-12-08, and the
     *  person saw only a black screen). Main thread only. */
    private TextView starting;
    /** The theme's canvas colour that covers the page view until a new surface has a picture. */
    private int canvas = 0xffffffff;
    /** uptimeMillis at onCreate, for the startup line. */
    private long createdMs;
    private final Handler main = new Handler(Looper.getMainLooper());
    private RenderThread renderThread;
    private Handler render;
    /** Written on the main thread, read on both. */
    private volatile double density = 1, displayHz = 60;
    private volatile boolean started;

    // Render thread only.
    private long host;
    private boolean surfaceReady, scheduled, resumed, keyboardShown;
    /** Main thread: the paste key above the soft keyboard (issue 1555). */
    private Button pasteKey;
    private int surfaceWidth, surfaceHeight;
    private long lastDeviceMs;
    private boolean memoryWarning;
    private final Choreographer.FrameCallback frame = this::doFrame;
    /** Render thread: one tick at the loop's wake time (a pod sync or a feed fetch that Lean made
     *  due while the loop is stopped; issue 1500). iOS has the same timer (async_view.rs). */
    private final Runnable wakeTick = this::schedule;
    /** The first presented frame after start or after a new surface; ms of the surface change. */
    private boolean presentedSinceSurface;
    /** The last tick answered TICK_AGAIN (render thread). */
    private boolean tickAgain;
    private long surfaceSetMs;
    private int surfaces;
    /** Android's performance hint session for the render thread (API 31 and later): the work of
     *  each tick is reported against the display period, so the scheduler gives the thread a
     *  big core and a higher clock (ADPF). Null where there is none. */
    private PerformanceHintManager.Session hint;
    private long hintTargetNs;

    /** A Looper thread with a large stack. The main thread waits only for its Handler to exist
     *  (the thread start), never for work on it. */
    private static final class RenderThread extends Thread {
        private Handler handler;

        RenderThread() { super(null, null, "foafnaut-render", RENDER_STACK_BYTES); }

        @Override
        public void run() {
            // The engine and the frame loop run here: the display priority of a UI thread, so
            // that the scheduler does not leave this thread on a little core at low clock
            // (moto g06: 2 Cortex-A75 and 6 Cortex-A55).
            try { Process.setThreadPriority(Process.THREAD_PRIORITY_URGENT_DISPLAY); }
            catch (RuntimeException e) { Log.w(TAG, "{\"foafnautAndroid\":{\"threadPriority\":\"refused\"}}"); }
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
        // Launch option for measured runs (issue 1528): --es sound off|on. The engine decides.
        String sound = intent.getStringExtra("sound");
        // The volume keys change the media volume, the stream that AAudio plays on.
        setVolumeControlStream(AudioManager.STREAM_MUSIC);
        prepareAudio(sound);
        density = getResources().getDisplayMetrics().density;
        FrameLayout root = new FrameLayout(this);
        root.setBackgroundColor(0xff000000);
        page = new PageView(this);
        page.getHolder().addCallback(this);
        FrameLayout.LayoutParams fill = new FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT, FrameLayout.LayoutParams.MATCH_PARENT, Gravity.TOP);
        root.addView(page, fill);
        // The paste key above the soft keyboard (issue 1555), shown while a text field of the page
        // or the chrome has the keyboard. It sends the Command-V key fact, as a hardware keyboard
        // does: the engine decides the edit and asks for the clipboard (host action paste). A
        // Button does not take the focus in touch mode, so the keyboard stays.
        pasteKey = new Button(this);
        pasteKey.setText("Paste");
        pasteKey.setContentDescription("Paste");
        pasteKey.setAllCaps(false);
        pasteKey.setVisibility(android.view.View.GONE);
        pasteKey.setOnClickListener(v -> send(h -> BubblePopNative.key(h, BubblePopNative.KEY_DOWN,
                BubblePopNative.HID_V, BubblePopNative.FLAG_COMMAND)));
        root.addView(pasteKey, new FrameLayout.LayoutParams(FrameLayout.LayoutParams.WRAP_CONTENT,
                FrameLayout.LayoutParams.WRAP_CONTENT, Gravity.BOTTOM | Gravity.START));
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
            // The paste key sits on the top edge of the keyboard (adjustResize: the bottom inset
            // includes the keyboard).
            FrameLayout.LayoutParams k = (FrameLayout.LayoutParams) pasteKey.getLayoutParams();
            int gap = (int) Math.round(4 * density);
            if (k.bottomMargin != bottom + gap || k.leftMargin != left + gap) {
                k.setMargins(left + gap, 0, 0, bottom + gap);
                pasteKey.setLayoutParams(k);
            }
            return insets;
        });
        // Until the first engine picture the page view shows the canvas colour of the theme (CSS
        // Color 4 system colour Canvas: white, or dark in night mode), not the black of an empty
        // surface (owner, 2026-12-08: "black screen"). A view background is drawn over the
        // surface, so it goes at the first presented frame. The page's own background colour
        // from the engine is not used yet (record section 15).
        boolean night = (getResources().getConfiguration().uiMode
                & android.content.res.Configuration.UI_MODE_NIGHT_MASK)
                == android.content.res.Configuration.UI_MODE_NIGHT_YES;
        canvas = night ? 0xff121212 : 0xffffffff;
        root.setBackgroundColor(canvas);
        page.setBackgroundColor(canvas);
        starting = new TextView(this);
        starting.setText("Foafnaut: starting");
        starting.setTextColor(night ? 0xffb0b0b0 : 0xff606060);
        starting.setTextSize(16);
        root.addView(starting, new FrameLayout.LayoutParams(FrameLayout.LayoutParams.WRAP_CONTENT,
                FrameLayout.LayoutParams.WRAP_CONTENT, Gravity.CENTER));
        createdMs = SystemClock.uptimeMillis();
        setContentView(root);
        renderThread = new RenderThread();
        renderThread.start();
        render = renderThread.handler();
        render.post(() -> start(roots, layers, browser));
    }

    /**
     * The page's sound goes to the engine's AAudio sink (formal/lean4/ffi/audio_sink.c, issue
     * 1528). The engine reads its environment: FOAFNAUT_AUDIO_SINK, FOAFNAUT_AUDIO_RATE (the
     * output rate that AudioManager reports) and FOAFNAUT_SOUND (the launch option). Set before
     * the engine starts a page. The host decides nothing about the sound.
     */
    private void prepareAudio(String sound) {
        try {
            android.system.Os.setenv("FOAFNAUT_AUDIO_SINK", "aaudio", false);
            AudioManager audio = (AudioManager) getSystemService(Context.AUDIO_SERVICE);
            String rate = audio == null ? null : audio.getProperty(AudioManager.PROPERTY_OUTPUT_SAMPLE_RATE);
            if (rate != null && rate.matches("[0-9]+")) android.system.Os.setenv("FOAFNAUT_AUDIO_RATE", rate, true);
            if ("on".equals(sound) || "off".equals(sound)) android.system.Os.setenv("FOAFNAUT_SOUND", sound, true);
            Log.i(TAG, "{\"bubblepopAudio\":\"session\",\"sink\":\"" + android.system.Os.getenv("FOAFNAUT_AUDIO_SINK")
                    + "\",\"rate\":\"" + rate + "\",\"launchSound\":\"" + (sound == null ? "" : sound) + "\"}");
        } catch (android.system.ErrnoException e) {
            Log.e(TAG, "{\"bubblepopAudio\":\"session\",\"error\":\"" + e.getMessage() + "\"}");
        }
    }

    /** Render thread: the fonts copy (18 MB on the first start) and the engine session. */
    private void start(String roots, int layers, int browser) {
        long t0 = SystemClock.uptimeMillis();
        try {
            if (roots != null) BubblePopNative.setTlsRoots(roots);
            // The system font size (Settings, Display, Font size): a fact for the engine's text
            // size (issue 1568). A change of it starts the activity again, so this call sees it.
            BubblePopNative.setFontScale(getResources().getConfiguration().fontScale);
            byte[] bytes = readAsset("FirstPage.html");
            String html = new String(bytes, StandardCharsets.UTF_8);
            File fonts = new File(getFilesDir(), "fonts");
            long t1 = SystemClock.uptimeMillis();
            copyIndexed("fonts", fonts, new File(fonts, ".copied"));
            long t2 = SystemClock.uptimeMillis();
            // The offline page (issue 1473): Particle Rex, shown at foafnaut://offline and when a
            // server cannot be reached. The engine decides when; the view host reads the folder.
            File offline = new File(getFilesDir(), "particle-rex");
            String offlineError = null;
            try { copyIndexed("particle-rex", offline, new File(getFilesDir(), "particle-rex.copied")); }
            catch (IOException e) { offlineError = String.valueOf(e.getMessage()); /* the browser starts with no offline page */ }
            long t2b = SystemClock.uptimeMillis();
            String commit = "";
            try { commit = new String(readAsset("build-commit.txt"), StandardCharsets.UTF_8).trim(); }
            catch (IOException e) { /* a build with no commit file */ }
            Log.i(TAG, "{\"bubblepopPage\":{\"file\":\"FirstPage.html\",\"bytes\":" + bytes.length
                    + ",\"commit\":\"" + commit + "\",\"layers\":" + layers + ",\"browser\":" + browser
                    + ",\"thread\":\"" + Thread.currentThread().getName() + "\"}}");
            // The bundled page is ours, so its sound may start with no tap (CLAUDE.md,
            // 2026-12-03): permitAudio 1 below (Risk.audioWithoutActivation, as on iOS). A page
            // from the network keeps the autoplay rule. Sound goes to AAudio (prepareAudio).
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
            // 1: set; 0: no index.html in the folder; -1: no path (bpk_view_set_offline_page).
            int offlineSet = BubblePopNative.setOfflinePage(host, offline.getAbsolutePath());
            Log.i(TAG, "{\"bubblepopOffline\":{\"path\":\"" + offline.getAbsolutePath()
                    + "\",\"files\":" + countFiles(offline) + ",\"copyMs\":" + (t2b - t2)
                    + ",\"set\":" + offlineSet
                    + (offlineError == null ? "" : ",\"copyError\":\"" + offlineError.replace("\"", "'") + "\"")
                    + "}}");
            long t3 = SystemClock.uptimeMillis();
            Log.i(TAG, "{\"bubblepopStartup\":{\"side\":\"host\",\"threadStartMs\":" + (t0 - createdMs)
                    + ",\"pageReadMs\":" + (t1 - t0) + ",\"fontsCopyMs\":" + (t2 - t1)
                    + ",\"offlineCopyMs\":" + (t2b - t2) + ",\"createMs\":" + (t3 - t2b)
                    + ",\"sinceOnCreateMs\":" + (t3 - createdMs) + "}}");
            startHint();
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

    @Override
    public void surfaceCreated(SurfaceHolder h) {
        Log.i(TAG, "{\"bubblepopSurface\":\"created\",\"uptimeMs\":" + SystemClock.uptimeMillis() + "}");
        // a new surface is empty (a return to the app): the canvas colour until its first picture
        page.setBackgroundColor(canvas);
    }

    @Override
    public void surfaceChanged(SurfaceHolder h, int format, int w, int hgt) {
        density = getResources().getDisplayMetrics().density;
        android.view.Surface surface = h.getSurface();
        int orientation = getResources().getConfiguration().orientation;
        android.util.DisplayMetrics dm = getResources().getDisplayMetrics();
        Log.i(TAG, "{\"bubblepopSurface\":\"changed\",\"width\":" + w + ",\"height\":" + hgt
                + ",\"orientation\":\"" + (orientation == android.content.res.Configuration.ORIENTATION_LANDSCAPE
                        ? "landscape" : orientation == android.content.res.Configuration.ORIENTATION_PORTRAIT ? "portrait" : "other")
                + "\",\"displayWidth\":" + dm.widthPixels + ",\"displayHeight\":" + dm.heightPixels
                + ",\"density\":" + dm.density + ",\"uptimeMs\":" + SystemClock.uptimeMillis() + "}");
        render.post(() -> {
            if (host == 0) return;
            BubblePopNative.setSurface(host, surface);
            surfaceReady = true;
            surfaces++;
            presentedSinceSurface = false;
            surfaceSetMs = SystemClock.uptimeMillis();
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
        Log.i(TAG, "{\"bubblepopSurface\":\"destroyed\",\"uptimeMs\":" + SystemClock.uptimeMillis() + "}");
        render.post(() -> {
            surfaceReady = false;
            if (host != 0) BubblePopNative.setSurface(host, null);
        });
    }

    @Override
    protected void onResume() {
        super.onResume();
        Log.i(TAG, "{\"bubblepopLifecycle\":\"resume\",\"uptimeMs\":" + SystemClock.uptimeMillis() + "}");
        render.post(() -> { resumed = true; schedule(); });
    }

    @Override
    protected void onPause() {
        Log.i(TAG, "{\"bubblepopLifecycle\":\"pause\",\"uptimeMs\":" + SystemClock.uptimeMillis() + "}");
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

    /** Render thread: the end of a pinch waits for the next presented frame (issue 1568). */
    private boolean awaitingPinchFrame;

    /** Main thread: the end of a pinch goes to the engine on the render thread. When the text size
     *  changed, the scaled frame stays until the next presented frame (take); else it ends now. */
    void pinchEnd(double factor, double focusYDp) {
        send(h -> {
            int bits = BubblePopNative.pinch(h, factor, focusYDp);
            boolean changed = (BubblePopNative.pinchDone() & 1) != 0;
            awaitingPinchFrame = changed;
            if (!changed) main.post(() -> page.pinchSettled("unchanged"));
            return bits;
        });
    }

    /** Render thread: takes the answer bits of the engine: the next frame, the keyboard, a host
     *  action. */
    private void take(int bits) {
        if ((bits & BubblePopNative.PRESENTED) != 0 && awaitingPinchFrame) {
            awaitingPinchFrame = false;
            main.post(() -> page.pinchSettled("presented"));
        }
        if ((bits & BubblePopNative.PRESENTED) != 0 && !presentedSinceSurface) {
            // Which black screen (start, return to the app, navigation) ends here, and when.
            presentedSinceSurface = true;
            Log.i(TAG, "{\"bubblepopSurface\":\"firstPresented\",\"surface\":" + surfaces
                    + ",\"msAfterSurface\":" + (SystemClock.uptimeMillis() - surfaceSetMs)
                    + ",\"msAfterOnCreate\":" + (SystemClock.uptimeMillis() - createdMs) + "}");
            main.post(() -> {
                if (starting != null) {
                    ((FrameLayout) starting.getParent()).removeView(starting);
                    starting = null;
                }
                // the cover colour goes: the surface has a picture now
                page.setBackground(null);
            });
        }
        if ((bits & BubblePopNative.HOST_ACTION) != 0) {
            String action = BubblePopNative.hostAction(host);
            main.post(() -> hostAction(action));
        }
        boolean keyboard = (bits & BubblePopNative.KEYBOARD) != 0;
        if (keyboard != keyboardShown) {
            keyboardShown = keyboard;
            // One line for each change: a keyboard that the loop shows and hides at each tick shows
            // here as a run of lines (trap 28 of skill foafnaut-android).
            Log.i(TAG, "{\"bubblepopKeyboard\":{\"show\":" + keyboard + ",\"uptimeMs\":" + SystemClock.uptimeMillis() + "}}");
            main.post(() -> {
                page.showKeyboard(keyboard);
                pasteKey.setVisibility(keyboard ? android.view.View.VISIBLE : android.view.View.GONE);
            });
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
        // While the page animates, the next vsync is asked for before this tick's work, so a
        // tick that takes longer than one display period starts the next one at the first vsync
        // after it, not one period later (2026-12-07, moto g06: render 17 to 21 ms at 60 Hz gave
        // a frame every 33 ms). It is taken back when the tick says the loop stops.
        if (tickAgain) {
            scheduled = true;
            Choreographer.getInstance().postFrameCallback(frame);
        }
        sendDeviceFacts();
        double d = density;
        double now = frameTimeNanos / 1e9;
        long work = System.nanoTime();
        int bits = BubblePopNative.tick(host, now, now + 1.0 / displayHz, surfaceWidth / d, surfaceHeight / d, d);
        reportHint(System.nanoTime() - work);
        tickAgain = (bits & BubblePopNative.TICK_AGAIN) != 0;
        if (!tickAgain && scheduled) {
            Choreographer.getInstance().removeFrameCallback(frame);
            scheduled = false;
        }
        // The loop stops at rest; a pod sync or a feed fetch that becomes due later needs a tick
        // then (cost: issue 1500, moto g06, an old 401 kept for more than 10 minutes).
        render.removeCallbacks(wakeTick);
        if (!tickAgain) {
            double wake = BubblePopNative.nextWake(host, now);
            if (wake >= 0) render.postDelayed(wakeTick, (long) Math.ceil(Math.min(wake, 86400.0) * 1000.0));
        }
        take(bits);
    }

    /** Render thread: a performance hint session for this thread (API 31+), target one display
     *  period. The tick's work time is reported after each tick. */
    private void startHint() {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.S) return;
        try {
            PerformanceHintManager phm = getSystemService(PerformanceHintManager.class);
            if (phm == null) return;
            hintTargetNs = (long) (1e9 / displayHz);
            // The render thread waits for the engine thread (engine_thread.rs), which does the
            // work: both are in the session. With the render thread alone the engine ran at a low
            // clock: 4.4 s for a turn that took 0.5 s on the start before (2026-12-08, issue 1495).
            int engine = BubblePopNative.engineTid();
            int[] tids = engine > 0 ? new int[] {Process.myTid(), engine} : new int[] {Process.myTid()};
            hint = phm.createHintSession(tids, hintTargetNs);
            Log.i(TAG, "{\"bubblepopHint\":{\"session\":" + (hint != null) + ",\"engineTid\":" + engine + ",\"targetMs\":"
                    + hintTargetNs / 1e6 + ",\"preferredRateNs\":" + phm.getPreferredUpdateRateNanos() + "}}");
        } catch (RuntimeException e) {
            Log.w(TAG, "{\"bubblepopHint\":{\"error\":\"" + e.getClass().getSimpleName() + "\"}}");
        }
    }

    private void reportHint(long workNs) {
        if (hint == null || workNs <= 0) return;
        long target = (long) (1e9 / displayHz);
        if (target != hintTargetNs) {
            hintTargetNs = target;
            hint.updateTargetWorkDuration(target);
        }
        hint.reportActualWorkDuration(workNs);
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
            } else if (o.has("paste")) {
                // The engine asks for the clipboard now (a row of its edit menu, issue 1518): the
                // text goes back to the render thread; mode "page" types it into the page control.
                String mode = o.getString("paste");
                ClipboardManager cb = (ClipboardManager) getSystemService(Context.CLIPBOARD_SERVICE);
                ClipData clip = cb.getPrimaryClip();
                CharSequence pasted = clip != null && clip.getItemCount() > 0
                    ? clip.getItemAt(0).coerceToText(this) : null;
                String text = pasted == null ? "" : pasted.toString();
                send(h -> BubblePopNative.paste(h, mode, text));
            } else if (o.has("podToken")) {
                // Lean chose the store (WebPod.tokenStore): "file" on Android.
                if ("file".equals(o.optString("store"))) writePodToken(o.getString("podToken"));
                else Log.e(TAG, "{\"foafnautAndroid\":{\"podToken\":\"no store\"}}");
            } else if (o.has("haptic")) {
                // A haptic that the engine asks for on a press, with "Haptics: on" (issue 1609).
                // VIRTUAL_KEY is the feedback of a key of the system navigation bar.
                if (page != null) page.performHapticFeedback(android.view.HapticFeedbackConstants.VIRTUAL_KEY);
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
            if (hint != null) { hint.close(); hint = null; }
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

    /** The folder `folder` of the APK assets to `to`, once for each list `<folder>-index.txt`: a
     *  start whose marker file names the list copies nothing (the walk of the assets took 118 ms
     *  on a second start of the moto g06, 2026-12-08). The first start copies the files of the
     *  list on 4 threads with no walk of the assets (482 ms before; issue 1495). An APK with no
     *  list copies as before. The fonts keep their marker in the folder (`fonts/.copied`); the
     *  offline page has it beside the folder, because the view host serves every file of that
     *  folder (`particle-rex.copied`). */
    private void copyIndexed(String folder, File to, File marker) throws IOException {
        byte[] index;
        try { index = readAsset(folder + "-index.txt"); }
        catch (IOException e) { copyAssetDir(getAssets(), folder, to); return; }
        String key = Integer.toHexString(java.util.Arrays.hashCode(index)) + " " + index.length;
        if (marker.exists()) {
            try (InputStream in = new java.io.FileInputStream(marker)) {
                if (new String(readAll(in), StandardCharsets.UTF_8).equals(key)) return;
            }
        }
        final java.util.List<String> paths = new java.util.ArrayList<>();
        for (String line : new String(index, StandardCharsets.UTF_8).split("\n")) {
            int space = line.lastIndexOf(' ');
            if (space > 0) paths.add(line.substring(0, space));
        }
        final AssetManager assets = getAssets();
        final IOException[] failed = new IOException[1];
        Thread[] workers = new Thread[4];
        for (int w = 0; w < workers.length; w++) {
            final int first = w;
            workers[w] = new Thread(() -> {
                byte[] buf = new byte[1 << 18];
                for (int i = first; i < paths.size(); i += workers.length) {
                    File out = new File(to, paths.get(i));
                    try {
                        out.getParentFile().mkdirs();
                        try (InputStream in = assets.open(folder + "/" + paths.get(i));
                             FileOutputStream os = new FileOutputStream(out)) {
                            for (int n; (n = in.read(buf)) > 0; ) os.write(buf, 0, n);
                        }
                    } catch (IOException e) {
                        synchronized (failed) { failed[0] = e; }
                    }
                }
            }, folder + "-copy-" + w);
            workers[w].start();
        }
        for (Thread t : workers) {
            try { t.join(); } catch (InterruptedException e) { Thread.currentThread().interrupt(); }
        }
        if (failed[0] != null) throw failed[0];
        try (FileOutputStream os = new FileOutputStream(marker)) {
            os.write(key.getBytes(StandardCharsets.UTF_8));
        }
    }

    /** The number of files in `dir` and in its subfolders (0 when `dir` does not exist). */
    private static int countFiles(File dir) {
        File[] entries = dir.listFiles();
        if (entries == null) return 0;
        int n = 0;
        for (File e : entries) n += e.isDirectory() ? countFiles(e) : 1;
        return n;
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
