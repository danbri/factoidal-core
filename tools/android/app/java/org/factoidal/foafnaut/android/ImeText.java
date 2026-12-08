package org.factoidal.foafnaut.android;

/**
 * The edits of the soft keyboard (an Android InputConnection) as the key events of the engine's
 * address field: typed code points, Backspace and Return. Pure Java with no Android class, so
 * tools/android/test_ime_text.py compiles and runs it on Linux.
 *
 * Why (issue https://github.com/danbri/factoidal-core/issues/1495, owner, 2026-12-08: "i couldn't
 * type in and visit an url"): a keyboard such as Gboard sends a word as composing text
 * (setComposingText "e", "ex", "exa", ...) and commits it later. Until 2026-12-08 PageView used
 * BaseInputConnection in its fallback mode for composing text: the letters stayed in the
 * connection's own buffer and went out at finishComposingText as one ACTION_MULTIPLE key event,
 * which PageView.sendKeyEvent dropped (it took ACTION_DOWN only). So the address field stayed
 * empty, and Go sent Return for an empty field.
 *
 * Rule: the text that the engine has from the current composition is kept here; each new
 * composition sends Backspace for the code points that changed and the new code points, so the
 * address field shows the word while it is typed. A commit does the same and ends the
 * composition. No browser decision is made here: the engine's address field decides what each
 * key does.
 */
final class ImeText {
    /** The engine's key events (bpk_loop_key kinds 9 and 16). */
    interface Keys {
        void text(int codePoint);
        void backspace();
        void enter();
    }

    private final Keys keys;
    private String composing = "";

    ImeText(Keys keys) { this.keys = keys; }

    /** The composing text the engine has now (for tests). */
    String composing() { return composing; }

    /** setComposingText. */
    void compose(CharSequence text) { replace(text == null ? "" : text.toString()); }

    /** commitText: the text replaces the composition; a line feed in it is Return. */
    void commit(CharSequence text) {
        String s = text == null ? "" : text.toString();
        int nl = s.indexOf('\n');
        replace(nl < 0 ? s : s.substring(0, nl));
        composing = "";
        if (nl >= 0) {
            keys.enter();
            String rest = s.substring(nl + 1);
            if (!rest.isEmpty()) commit(rest);
        }
    }

    /** finishComposingText: the engine keeps the text it has. */
    void finish() { composing = ""; }

    /** deleteSurroundingText(before, after): Backspace `before` times (at least once when both
     *  are 0 is wrong: nothing is deleted then). The composition ends first. */
    void delete(int before) {
        composing = "";
        for (int i = 0; i < before; i++) keys.backspace();
    }

    /** performEditorAction (Go): the composition stays in the field, then Return. */
    void action() {
        composing = "";
        keys.enter();
    }

    /** A KeyEvent ACTION_MULTIPLE with characters (the fallback of some keyboards). */
    void characters(String chars) {
        composing = "";
        if (chars != null) commit(chars);
    }

    /** The keyboard was shown or hidden: a new field state. */
    void reset() { composing = ""; }

    private void replace(String next) {
        int p = 0, n = Math.min(composing.length(), next.length());
        while (p < n && composing.charAt(p) == next.charAt(p)) p++;
        if (p > 0 && Character.isHighSurrogate(composing.charAt(p - 1))) p--;
        int remove = composing.codePointCount(p, composing.length());
        for (int i = 0; i < remove; i++) keys.backspace();
        for (int i = p; i < next.length(); ) {
            int cp = next.codePointAt(i);
            i += Character.charCount(cp);
            keys.text(cp);
        }
        composing = next;
    }
}
