package org.factoidal.foafnaut.android;

import android.content.Context;
import android.text.InputType;
import android.view.GestureDetector;
import android.view.KeyEvent;
import android.view.MotionEvent;
import android.view.ScaleGestureDetector;
import android.os.SystemClock;
import android.util.Log;
import android.view.SurfaceView;
import android.view.VelocityTracker;
import android.view.ViewConfiguration;
import android.view.inputmethod.BaseInputConnection;
import android.view.inputmethod.EditorInfo;
import android.view.inputmethod.InputConnection;
import android.view.inputmethod.InputMethodManager;

/**
 * The surface of the page and its input. Touches go to the engine in dp from the top left of the
 * view: the browser chrome first, then the page (frame_loop.rs bpk_loop_touch). A finger that
 * moves more than the platform's touch slop becomes a pan: the touch is cancelled (as a
 * UIPanGestureRecognizer cancels it on iOS) and the movement goes to the engine, which decides
 * the scroll and the fling (bpk_loop_pan). A long press asks the engine for its touch menu. The
 * keyboard sends typed code points and the keys Return, Backspace and the arrows to the loop
 * (bpk_loop_key), which sends them to the focused page control or to the address field of the
 * chrome (frame_policy.rs key_route). The keyboard shows while the loop's answer bits say so
 * (frame_policy.rs keyboard_wanted). No decision is made here. Each call goes to the render thread
 * (FoafnautActivity.send) and this method returns at once: the main thread does not wait for a
 * frame that the engine is making.
 */
final class PageView extends SurfaceView {
    private final FoafnautActivity activity;
    private final int slop;
    private final GestureDetector longPress;
    private final ScaleGestureDetector pinch;
    private VelocityTracker velocity;
    private float downX, downY, lastY;
    private boolean panning, pressed, keyboard;
    /** The pinch (issue https://github.com/danbri/factoidal-core/issues/1568). While the fingers
     *  move, the view's scale about the focus changes: the frame on the screen is scaled by the
     *  compositor (SurfaceView follows the view's transform since Android 7), with no engine call,
     *  no layout and no raster. The limits come from the engine (pinchLimits). At the end the
     *  engine saves the site's text size; the scale stays until its new frame is presented. */
    private float pinchScale = 1f, pinchMin = 0.5f, pinchMax = 3f, pinchFocusY;
    private long pinchStartMs, pinchLastMs, pinchEndMs;
    private int pinchUpdates;
    private long pinchMaxGapMs;
    private boolean pinching, settling;

    PageView(FoafnautActivity activity) {
        super(activity);
        this.activity = activity;
        slop = ViewConfiguration.get(activity).getScaledTouchSlop();
        setFocusable(true);
        setFocusableInTouchMode(true);
        longPress = new GestureDetector(activity, new GestureDetector.SimpleOnGestureListener() {
            @Override
            public void onLongPress(MotionEvent e) {
                if (!activity.started() || panning) return;
                double d = activity.density();
                double x = e.getX() / d, y = e.getY() / d, t = e.getEventTime() / 1000.0;
                // The engine's menu takes the next taps: this touch ends here, on both threads.
                pressed = false;
                activity.send(h -> {
                    int bits = BubblePopNative.longPress(h, x, y);
                    return bits == 0 ? BubblePopNative.touch(h, BubblePopNative.TOUCH_CANCEL, x, y, t)
                            : BubblePopNative.touch(h, BubblePopNative.TOUCH_CANCEL, x, y, t) | bits;
                });
            }
        });
        pinch = new ScaleGestureDetector(activity, new ScaleGestureDetector.SimpleOnScaleGestureListener() {
            @Override
            public boolean onScaleBegin(ScaleGestureDetector d) {
                if (!activity.started()) return false;
                long limits = BubblePopNative.pinchLimits();
                pinchMin = (limits >>> 32) / 1000f;
                pinchMax = (limits & 0xffffffffL) / 1000f;
                pinchScale = 1f;
                pinchFocusY = d.getFocusY();
                pinchStartMs = pinchLastMs = SystemClock.uptimeMillis();
                pinchUpdates = 0;
                pinchMaxGapMs = 0;
                pinching = true;
                settling = false;
                // The pinch takes the fingers: a press or a pan ends here.
                double dd = activity.density();
                double x = d.getFocusX() / dd, y = d.getFocusY() / dd, t = pinchStartMs / 1000.0;
                if (pressed) activity.send(h -> BubblePopNative.touch(h, BubblePopNative.TOUCH_CANCEL, x, y, t));
                if (panning) activity.send(h -> BubblePopNative.pan(h, 4, 0, 0, activity.targetSeconds()));
                pressed = false;
                panning = false;
                setPivotX(d.getFocusX());
                setPivotY(d.getFocusY());
                return true;
            }

            @Override
            public boolean onScale(ScaleGestureDetector d) {
                pinchScale = Math.max(pinchMin, Math.min(pinchMax, pinchScale * d.getScaleFactor()));
                setScaleX(pinchScale);
                setScaleY(pinchScale);
                long now = SystemClock.uptimeMillis();
                long gap = now - pinchLastMs;
                pinchLastMs = now;
                pinchUpdates++;
                if (pinchUpdates > 1) pinchMaxGapMs = Math.max(pinchMaxGapMs, gap);
                Log.i("Foafnaut", "{\"bubblepopPinchUpdate\":{\"ms\":" + (now - pinchStartMs) + ",\"gapMs\":" + gap
                        + ",\"scale\":" + pinchScale + "}}");
                return true;
            }

            @Override
            public void onScaleEnd(ScaleGestureDetector d) {
                pinching = false;
                settling = true;
                pinchEndMs = SystemClock.uptimeMillis();
                Log.i("Foafnaut", "{\"bubblepopPinchEnd\":{\"gestureMs\":" + (pinchEndMs - pinchStartMs)
                        + ",\"updates\":" + pinchUpdates + ",\"maxGapMs\":" + pinchMaxGapMs
                        + ",\"scale\":" + pinchScale + "}}");
                double factor = pinchScale, focus = pinchFocusY / activity.density();
                activity.pinchEnd(factor, focus);
                // A frame that never comes (an error on the render thread) does not keep the scale.
                postDelayed(() -> pinchSettled("timeout"), 3000);
            }
        });
    }

    /** Main thread: the engine's frame at the new size is on the screen (or no new frame comes):
     *  the scale of the gesture ends. */
    void pinchSettled(String why) {
        if (!settling) return;
        settling = false;
        setScaleX(1f);
        setScaleY(1f);
        Log.i("Foafnaut", "{\"bubblepopPinchSettle\":{\"ms\":" + (SystemClock.uptimeMillis() - pinchEndMs)
                + ",\"by\":\"" + why + "\"}}");
    }

    @Override
    public boolean onTouchEvent(MotionEvent e) {
        if (!activity.started()) return false;
        pinch.onTouchEvent(e);
        if (pinching || e.getPointerCount() > 1) {
            // Two fingers: the pinch has the touch (onScaleBegin ended a press or a pan).
            if (e.getActionMasked() == MotionEvent.ACTION_UP || e.getActionMasked() == MotionEvent.ACTION_CANCEL) end();
            return true;
        }
        longPress.onTouchEvent(e);
        double d = activity.density();
        double x = e.getX() / d, y = e.getY() / d, t = e.getEventTime() / 1000.0;
        switch (e.getActionMasked()) {
            case MotionEvent.ACTION_DOWN:
                velocity = VelocityTracker.obtain();
                velocity.addMovement(e);
                downX = e.getX();
                downY = e.getY();
                lastY = e.getY();
                panning = false;
                pressed = true;
                activity.send(h -> BubblePopNative.touch(h, BubblePopNative.TOUCH_DOWN, x, y, t));
                return true;
            case MotionEvent.ACTION_MOVE:
                if (velocity != null) velocity.addMovement(e);
                if (!panning && Math.hypot(e.getX() - downX, e.getY() - downY) > slop) {
                    panning = true;
                    if (pressed) {
                        pressed = false;
                        activity.send(h -> BubblePopNative.touch(h, BubblePopNative.TOUCH_CANCEL, x, y, t));
                    }
                    activity.send(h -> BubblePopNative.pan(h, 1, 0, 0, activity.targetSeconds()));
                }
                if (panning) {
                    double dy = (e.getY() - lastY) / d;
                    lastY = e.getY();
                    activity.send(h -> BubblePopNative.pan(h, 2, dy, 0, activity.targetSeconds()));
                } else if (pressed) {
                    activity.send(h -> BubblePopNative.touch(h, BubblePopNative.TOUCH_MOVE, x, y, t));
                }
                return true;
            case MotionEvent.ACTION_UP:
                if (panning) {
                    double v = 0;
                    if (velocity != null) {
                        velocity.addMovement(e);
                        velocity.computeCurrentVelocity(1000);
                        v = velocity.getYVelocity() / d / 1000.0;   // dp per ms
                    }
                    double speed = v;
                    activity.send(h -> BubblePopNative.pan(h, 3, 0, speed, activity.targetSeconds()));
                } else if (pressed) {
                    activity.send(h -> BubblePopNative.touch(h, BubblePopNative.TOUCH_UP, x, y, t));
                }
                end();
                return true;
            case MotionEvent.ACTION_CANCEL:
                if (panning) activity.send(h -> BubblePopNative.pan(h, 4, 0, 0, activity.targetSeconds()));
                else if (pressed) activity.send(h -> BubblePopNative.touch(h, BubblePopNative.TOUCH_CANCEL, x, y, t));
                end();
                return true;
            default:
                return true;
        }
    }

    private void end() {
        panning = false;
        pressed = false;
        if (velocity != null) {
            velocity.recycle();
            velocity = null;
        }
    }

    /** The engine says whether its address field has the focus; the soft keyboard follows.
     *  restartInput makes the keyboard ask for a new input connection: the view had the focus
     *  before the field had it, so without it the keyboard may keep the connection of a view that
     *  was not a text editor and show nothing. */
    void showKeyboard(boolean on) {
        if (on == keyboard) return;
        keyboard = on;
        ime.reset();
        InputMethodManager imm = (InputMethodManager) getContext().getSystemService(Context.INPUT_METHOD_SERVICE);
        if (on) {
            requestFocus();
            imm.restartInput(this);
            imm.showSoftInput(this, InputMethodManager.SHOW_IMPLICIT);
        } else {
            imm.hideSoftInputFromWindow(getWindowToken(), 0);
            imm.restartInput(this);
        }
    }

    /** The keyboard's edits as engine keys (ImeText): composing text is sent while it is typed. */
    private final ImeText ime = new ImeText(new ImeText.Keys() {
        @Override public void text(int codePoint) { send(BubblePopNative.KEY_TEXT, codePoint); }
        @Override public void backspace() { send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_BACKSPACE); }
        @Override public void enter() { send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_RETURN); }
    });

    @Override public boolean onCheckIsTextEditor() { return keyboard; }

    @Override
    public InputConnection onCreateInputConnection(EditorInfo info) {
        info.inputType = InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_URI
                | InputType.TYPE_TEXT_FLAG_NO_SUGGESTIONS;
        info.imeOptions = EditorInfo.IME_ACTION_GO | EditorInfo.IME_FLAG_NO_EXTRACT_UI
                | EditorInfo.IME_FLAG_NO_FULLSCREEN;
        info.initialSelStart = 0;
        info.initialSelEnd = 0;
        // Every edit is overridden: the base class's own buffer is never used, so it never sends
        // its text as one ACTION_MULTIPLE key event (the defect of 2026-12-08, ImeText).
        return new BaseInputConnection(this, false) {
            @Override public boolean setComposingText(CharSequence text, int newCursorPosition) {
                ime.compose(text); return true;
            }
            @Override public boolean commitText(CharSequence text, int newCursorPosition) {
                ime.commit(text); return true;
            }
            @Override public boolean finishComposingText() { ime.finish(); return true; }
            @Override public boolean setComposingRegion(int start, int end) { return true; }
            @Override public boolean deleteSurroundingText(int before, int after) {
                ime.delete(before); return true;
            }
            @Override public boolean performEditorAction(int action) { ime.action(); return true; }
            @Override public CharSequence getTextBeforeCursor(int n, int flags) { return ""; }
            @Override public CharSequence getTextAfterCursor(int n, int flags) { return ""; }
            @Override
            public boolean sendKeyEvent(KeyEvent event) {
                if (event.getAction() == KeyEvent.ACTION_MULTIPLE && event.getCharacters() != null) {
                    ime.characters(event.getCharacters());
                    return true;
                }
                if (event.getAction() == KeyEvent.ACTION_DOWN) {
                    ime.finish();
                    return keyDown(event.getKeyCode(), event);
                }
                return true;
            }
        };
    }

    @Override
    public boolean onKeyDown(int keyCode, KeyEvent event) {
        if (keyDown(keyCode, event)) return true;
        return super.onKeyDown(keyCode, event);
    }

    private boolean keyDown(int keyCode, KeyEvent event) {
        if (!activity.started() || !keyboard) return false;
        switch (keyCode) {
            case KeyEvent.KEYCODE_ENTER: send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_RETURN); return true;
            case KeyEvent.KEYCODE_DEL: send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_BACKSPACE); return true;
            case KeyEvent.KEYCODE_ESCAPE: send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_ESCAPE); return true;
            case KeyEvent.KEYCODE_DPAD_LEFT: send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_LEFT); return true;
            case KeyEvent.KEYCODE_DPAD_RIGHT: send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_RIGHT); return true;
            default:
                int cp = event.getUnicodeChar();
                if (cp > 0) { send(BubblePopNative.KEY_TEXT, cp); return true; }
                return false;
        }
    }

    private void send(int kind, int key) {
        activity.send(h -> BubblePopNative.key(h, kind, key, 0));
    }
}
