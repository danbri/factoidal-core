package org.factoidal.foafnaut.android;

import java.util.ArrayList;
import java.util.List;

/** Run by tools/android/test_ime_text.py. Drives ImeText with the edit sequences of a keyboard
 *  that composes words (Gboard) and of one that commits each letter, and keeps the engine's
 *  address field as the keys would change it (text at the caret, Backspace, Return = go). */
final class ImeTextTest {
    static int pass, fail;

    static final class Field implements ImeText.Keys {
        final StringBuilder text = new StringBuilder();
        final List<String> went = new ArrayList<>();
        @Override public void text(int cp) { text.appendCodePoint(cp); }
        @Override public void backspace() {
            if (text.length() == 0) return;
            int cp = text.codePointBefore(text.length());
            text.setLength(text.length() - Character.charCount(cp));
        }
        @Override public void enter() { went.add(text.toString()); }
    }

    static void check(String what, boolean ok, String detail) {
        if (ok) pass++; else fail++;
        System.out.println((ok ? "PASS " : "FAIL ") + what + (ok ? "" : "  " + detail));
    }

    public static void main(String[] args) {
        // Gboard: composing text grows letter by letter, then Go (with or without a finish).
        Field f = new Field(); ImeText ime = new ImeText(f);
        for (String s : new String[] {"e", "ex", "exa", "exam", "examp", "exampl", "example"}) ime.compose(s);
        check("composing text shows in the field while it is typed", f.text.toString().equals("example"), f.text.toString());
        ime.commit("example.");
        ime.compose("o"); ime.compose("or"); ime.compose("org");
        ime.finish();
        ime.action();
        check("compose, commit, compose, finish, Go goes to example.org",
              f.went.size() == 1 && f.went.get(0).equals("example.org"), f.went.toString());

        // A correction of the composing word (Gboard autocorrect replaces it).
        f = new Field(); ime = new ImeText(f);
        ime.compose("teh"); ime.commit("the");
        check("a commit that corrects the composing word replaces it", f.text.toString().equals("the"), f.text.toString());

        // Backspace while composing, and deleteSurroundingText after a commit.
        f = new Field(); ime = new ImeText(f);
        ime.compose("abc"); ime.compose("ab"); ime.commit("ab"); ime.delete(1);
        check("composing Backspace and deleteSurroundingText", f.text.toString().equals("a"), f.text.toString());

        // A keyboard that commits each letter, and a line feed for Return.
        f = new Field(); ime = new ImeText(f);
        for (String s : new String[] {"h", "t", "t", "p", "s", ":", "/", "/", "a", ".", "b"}) ime.commit(s);
        ime.commit("\n");
        check("one commit for each letter, then a line feed goes", f.went.size() == 1 && f.went.get(0).equals("https://a.b"), f.went.toString());

        // ACTION_MULTIPLE characters (the old defect: these were dropped).
        f = new Field(); ime = new ImeText(f);
        ime.characters("example.com"); ime.action();
        check("ACTION_MULTIPLE characters reach the field", f.went.size() == 1 && f.went.get(0).equals("example.com"), f.went.toString());

        // Code points outside the BMP are one key each, and a change after one is exact.
        f = new Field(); ime = new ImeText(f);
        ime.compose("a😀"); ime.compose("a😁"); ime.commit("a😁");
        check("a change after a surrogate pair", f.text.toString().equals("a😁"), f.text.toString());

        // deleteSurroundingText(0, 0) deletes nothing.
        f = new Field(); ime = new ImeText(f);
        ime.commit("ab"); ime.delete(0);
        check("deleteSurroundingText(0, 0) deletes nothing", f.text.toString().equals("ab"), f.text.toString());

        System.out.println(pass + " pass, " + fail + " fail (out of " + (pass + fail) + ")");
        System.exit(fail == 0 ? 0 : 1);
    }
}
