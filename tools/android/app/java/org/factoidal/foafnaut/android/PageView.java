package org.factoidal.foafnaut.android;

import android.content.Context;
import android.text.InputType;
import android.view.GestureDetector;
import android.view.KeyEvent;
import android.view.MotionEvent;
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
 * keyboard sends typed code points and the keys Return, Backspace and the arrows to the address
 * field of the chrome. No decision is made here. Each call goes to the render thread
 * (FoafnautActivity.send) and this method returns at once: the main thread does not wait for a
 * frame that the engine is making.
 */
final class PageView extends SurfaceView {
    private final FoafnautActivity activity;
    private final int slop;
    private final GestureDetector longPress;
    private VelocityTracker velocity;
    private float downX, downY, lastY;
    private boolean panning, pressed, keyboard;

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
    }

    @Override
    public boolean onTouchEvent(MotionEvent e) {
        if (!activity.started()) return false;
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

    /** The engine says whether its address field has the focus; the soft keyboard follows. */
    void showKeyboard(boolean on) {
        if (on == keyboard) return;
        keyboard = on;
        InputMethodManager imm = (InputMethodManager) getContext().getSystemService(Context.INPUT_METHOD_SERVICE);
        if (on) {
            requestFocus();
            imm.showSoftInput(this, 0);
        } else {
            imm.hideSoftInputFromWindow(getWindowToken(), 0);
        }
    }

    @Override public boolean onCheckIsTextEditor() { return keyboard; }

    @Override
    public InputConnection onCreateInputConnection(EditorInfo info) {
        info.inputType = InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_URI;
        info.imeOptions = EditorInfo.IME_ACTION_GO | EditorInfo.IME_FLAG_NO_EXTRACT_UI;
        return new BaseInputConnection(this, false) {
            @Override
            public boolean commitText(CharSequence text, int newCursorPosition) {
                String s = text.toString();
                for (int i = 0; i < s.length(); ) {
                    int cp = s.codePointAt(i);
                    i += Character.charCount(cp);
                    if (cp == '\n') send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_RETURN);
                    else send(BubblePopNative.KEY_TEXT, cp);
                }
                return true;
            }

            @Override
            public boolean deleteSurroundingText(int before, int after) {
                for (int i = 0; i < Math.max(before, 1); i++) send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_BACKSPACE);
                return true;
            }

            @Override
            public boolean performEditorAction(int action) {
                send(BubblePopNative.KEY_DOWN, BubblePopNative.HID_RETURN);
                return true;
            }

            @Override
            public boolean sendKeyEvent(KeyEvent event) {
                if (event.getAction() == KeyEvent.ACTION_DOWN) return keyDown(event.getKeyCode(), event);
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
