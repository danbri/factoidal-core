/-
L4Factoidal.DOM.Editing.TextControl — editing commands in a text control.

`document.execCommand` when the focused element is an `input` (text, search, url, tel,
password) or a `textarea`: the command edits the control's value and selection, not the
document (HTML §4.10.5.2.10 "text control selection"; no draft says what each command does
there, and `editing/other/exec-command-with-text-editor.tentative.html` records what
browsers do). The value is a list of characters and the selection two indexes into it.

`textEdit` is the whole decision: which commands are enabled in a text control, the value
and selection after one, and the `inputType` of the `input` event it fires.

Proved: `textEdit_ok` (the selection stays inside the value), `textEdit_delete_range`
and `textEdit_insert` (the value after deleting a selection and after inserting text),
`textEdit_singleLine` (no line feed enters a single-line control by `insertText`).
-/
import L4Factoidal.DOM.Editing.Style

namespace L4Factoidal.DOM.Editing

/-- The value of a text control and its selection: `start` and `stop` are indexes of
characters, `start ≤ stop ≤ chars.length` (`TextSel.ok`). -/
structure TextSel where
  chars : List Char
  start : Nat
  stop : Nat
  deriving Repr, BEq, DecidableEq

def TextSel.ok (t : TextSel) : Prop := t.start ≤ t.stop ∧ t.stop ≤ t.chars.length

/-- The value with the characters from `a` to `b` replaced by `ins`, the caret after them. -/
def TextSel.replace (t : TextSel) (a b : Nat) (ins : List Char) : TextSel :=
  { chars := t.chars.take a ++ ins ++ t.chars.drop b, start := a + ins.length, stop := a + ins.length }

/-- The commands that edit a text control. The others are not enabled there. -/
def textCommands : List String :=
  ["delete", "forwarddelete", "inserttext", "insertparagraph", "insertlinebreak", "selectall"]

private def insertionChars (multiline : Bool) (arg : List Char) : List Char :=
  if multiline then arg else arg.filter fun c => c != '\n' && c != '\r'

/-- A command in a text control (`multiline`: a `textarea`): `none` when the command is
not enabled there; else the value and selection after it, and the `inputType` of its
`input` event (`none`: no event, the value did not change). -/
def textEdit (multiline : Bool) (command : String) (arg : List Char) (t : TextSel) : Option (TextSel × Option String) :=
  match command with
  | "delete" =>
    if t.start < t.stop then some (t.replace t.start t.stop [], some "deleteContentBackward")
    else if t.start == 0 then some (t, none)
    else some (t.replace (t.start - 1) t.start [], some "deleteContentBackward")
  | "forwarddelete" =>
    if t.start < t.stop then some (t.replace t.start t.stop [], some "deleteContentForward")
    else if t.stop ≥ t.chars.length then some (t, none)
    else some (t.replace t.start (t.start + 1) [], some "deleteContentForward")
  | "inserttext" =>
    let ins := insertionChars multiline arg
    some (t.replace t.start t.stop ins, some "insertText")
  -- the default action of a drop of text (HTML §6.11.5; Input Events `insertFromDrop`); only
  -- the drag code asks for it (`"@drop-text"` of the prelude), it is not an `execCommand` name
  | "insertfromdrop" =>
    let ins := insertionChars multiline arg
    some (t.replace t.start t.stop ins, some "insertFromDrop")
  | "insertparagraph" =>
    if multiline then some (t.replace t.start t.stop ['\n'], some "insertParagraph") else none
  | "insertlinebreak" =>
    if multiline then some (t.replace t.start t.stop ['\n'], some "insertLineBreak") else none
  | "selectall" => some ({ t with start := 0, stop := t.chars.length }, none)
  -- Caret keys of the user (issue https://github.com/danbri/factoidal-core/issues/1578;
  -- `TextKeys.caretKeyCommand`): the selection moves, the value does not, and no `input`
  -- event is fired. With no selection direction kept, Shift extends the start to the left and
  -- the end to the right.
  | "@caretleft" =>
    let p := if t.start < t.stop then t.start else t.start - 1
    some ({ t with start := p, stop := p }, none)
  | "@caretright" =>
    let p := if t.start < t.stop then t.stop else min t.chars.length (t.stop + 1)
    some ({ t with start := p, stop := p }, none)
  | "@caretstart" => some ({ t with start := 0, stop := 0 }, none)
  | "@caretend" => some ({ t with start := t.chars.length, stop := t.chars.length }, none)
  | "@extendleft" => some ({ t with start := t.start - 1 }, none)
  | "@extendright" => some ({ t with stop := min t.chars.length (t.stop + 1) }, none)
  | "@extendstart" => some ({ t with start := 0 }, none)
  | "@extendend" => some ({ t with stop := t.chars.length }, none)
  | _ => none

theorem TextSel.replace_ok (t : TextSel) (a b : Nat) (ins : List Char) (hab : a ≤ b) (hb : b ≤ t.chars.length) :
    (t.replace a b ins).ok := by
  simp only [TextSel.ok, TextSel.replace, List.length_append, List.length_take, List.length_drop]
  omega

/-- In bounds. Says: a command leaves the selection of a text control inside its value
(start ≤ end ≤ length) when it was inside before. Does not say: that the offsets a page
reads are these indexes (the page counts UTF-16 code units; the glue converts). -/
theorem textEdit_ok (multiline : Bool) (command : String) (arg : List Char) (t : TextSel) (h : t.ok)
    (r : TextSel × Option String) (hr : textEdit multiline command arg t = some r) : r.1.ok := by
  obtain ⟨h1, h2⟩ := h
  unfold textEdit at hr
  repeat' split at hr
  all_goals first
    | (cases hr; exact ⟨h1, h2⟩)
    | (cases hr; exact ⟨Nat.zero_le _, Nat.le_refl _⟩)
    | (cases hr; apply TextSel.replace_ok <;> simp_all <;> omega)
    | (cases hr; simp only [TextSel.ok]; omega)
    | (cases hr; simp only [TextSel.ok]; split <;> omega)
    | cases hr

/-- Deleting a selection. Says: `delete` with a selection that is not collapsed removes
exactly the selected characters and leaves the caret where the selection started. Does
not say: what `delete` removes at a caret (one character before it; a grapheme cluster
is not kept whole). -/
theorem textEdit_delete_range (multiline : Bool) (arg : List Char) (t : TextSel) (h : t.start < t.stop) :
    textEdit multiline "delete" arg t =
      some ({ chars := t.chars.take t.start ++ t.chars.drop t.stop, start := t.start, stop := t.start },
        some "deleteContentBackward") := by
  simp [textEdit, h, TextSel.replace]

/-- Backspace at a caret. Says: `delete` (Backspace) at a collapsed caret after position 0
removes the one character before the caret in logical order, the character at index
`start - 1` of the stored value, and puts the caret there. The value is stored in logical
order and `textEdit` takes no direction, so the same character goes in left-to-right, in
right-to-left and in mixed text, wherever the glyph is drawn (HTML, "the directionality";
https://github.com/danbri/factoidal-core/issues/1481). Does not say: that the caret a person
sees is the logical caret (visual caret placement in mixed text is not done), nor that a
grapheme cluster is kept whole (one character is removed). -/
theorem textEdit_delete_caret (multiline : Bool) (arg : List Char) (t : TextSel)
    (hc : t.start = t.stop) (h0 : 0 < t.start) :
    textEdit multiline "delete" arg t =
      some ({ chars := t.chars.take (t.start - 1) ++ t.chars.drop t.start, start := t.start - 1,
              stop := t.start - 1 }, some "deleteContentBackward") := by
  have h1 : ¬ t.start < t.stop := by omega
  have h2 : (t.start == 0) = false := by simp; omega
  simp [textEdit, h1, h2, TextSel.replace]

/-- Typed text in mixed-direction text: typing a right-to-left letter after left-to-right
text stores it after them, in logical order. -/
example : textEdit true "inserttext" "ש".toList ⟨"ab".toList, 2, 2⟩ =
    some (⟨"abש".toList, 3, 3⟩, some "insertText") := by decide

/-- Inserting text. Says: `insertText` in a `textarea` replaces the selection by the text
and puts the caret after it. Does not say: anything about a single-line control, where
line feeds are dropped first (`textEdit_singleLine`). -/
theorem textEdit_insert (arg : List Char) (t : TextSel) :
    textEdit true "inserttext" arg t =
      some ({ chars := t.chars.take t.start ++ arg ++ t.chars.drop t.stop, start := t.start + arg.length,
              stop := t.start + arg.length }, some "insertText") := by
  simp [textEdit, TextSel.replace, insertionChars]

/-- Single line. Says: `insertText` in a single-line control never adds a line feed or
carriage return that the value did not have. Does not say: that the value had none. -/
theorem textEdit_singleLine (arg : List Char) (t : TextSel) (r : TextSel × Option String)
    (hr : textEdit false "inserttext" arg t = some r) (c : Char) (hc : c ∈ r.1.chars) (hn : c = '\n' ∨ c = '\r') :
    c ∈ t.chars := by
  simp only [textEdit, insertionChars, Bool.false_eq_true, if_false, Option.some.injEq] at hr
  subst hr
  simp only [TextSel.replace, List.mem_append, List.mem_filter] at hc
  rcases hc with (hc | hc) | hc
  · exact List.mem_of_mem_take hc
  · rcases hn with hn | hn <;> simp [hn] at hc
  · exact List.mem_of_mem_drop hc

#guard textEdit false "delete" [] ⟨"abc".toList, 2, 2⟩ == some (⟨"ac".toList, 1, 1⟩, some "deleteContentBackward")
#guard textEdit false "delete" [] ⟨"abc".toList, 1, 2⟩ == some (⟨"ac".toList, 1, 1⟩, some "deleteContentBackward")
#guard textEdit false "delete" [] ⟨"aשb".toList, 2, 2⟩ == some (⟨"ab".toList, 1, 1⟩, some "deleteContentBackward")
#guard textEdit false "forwarddelete" [] ⟨"abc".toList, 1, 1⟩ == some (⟨"ac".toList, 1, 1⟩, some "deleteContentForward")
#guard textEdit false "selectall" [] ⟨"abc".toList, 1, 2⟩ == some (⟨"abc".toList, 0, 3⟩, none)
#guard textEdit false "@caretright" [] ⟨"abc".toList, 0, 0⟩ == some (⟨"abc".toList, 1, 1⟩, none)
#guard textEdit false "@caretright" [] ⟨"abc".toList, 3, 3⟩ == some (⟨"abc".toList, 3, 3⟩, none)
#guard textEdit false "@caretleft" [] ⟨"abc".toList, 0, 3⟩ == some (⟨"abc".toList, 0, 0⟩, none)
#guard textEdit false "@caretend" [] ⟨"abc".toList, 0, 0⟩ == some (⟨"abc".toList, 3, 3⟩, none)
#guard textEdit false "@extendleft" [] ⟨"abc".toList, 2, 2⟩ == some (⟨"abc".toList, 1, 2⟩, none)
#guard textEdit false "inserttext" "**inserted**".toList ⟨"abc".toList, 1, 2⟩ ==
  some (⟨"a**inserted**c".toList, 13, 13⟩, some "insertText")
#guard textEdit true "insertparagraph" [] ⟨"abc".toList, 1, 2⟩ == some (⟨"a\nc".toList, 2, 2⟩, some "insertParagraph")
#guard textEdit false "insertparagraph" [] ⟨"abc".toList, 1, 2⟩ == none
#guard textEdit false "bold" [] ⟨"abc".toList, 1, 2⟩ == none

/-- The index of the character at UTF-16 offset `units` (an offset inside a surrogate
pair is the index after the pair). -/
def indexOfUnits (cs : List Char) (units : Nat) : Nat := Id.run do
  let mut n := 0
  let mut i := 0
  for c in cs do
    if n ≥ units then break
    n := n + (if c.val.toNat ≥ 0x10000 then 2 else 1)
    i := i + 1
  return i

/-- The UTF-16 offset of the character at index `i`. -/
def unitsOfIndex (cs : List Char) (i : Nat) : Nat :=
  (cs.take i).foldl (fun n c => n + (if c.val.toNat ≥ 0x10000 then 2 else 1)) 0

#guard indexOfUnits "a😀b".toList 3 == 2
#guard unitsOfIndex "a😀b".toList 2 == 3

/-- A UTF-16 prefix that ends before a character that would cross the limit. -/
def takeUnits (cs : List Char) (limit : Nat) : List Char :=
  let i := indexOfUnits cs limit
  cs.take (if unitsOfIndex cs i ≤ limit then i else i - 1)

/-- Limit an insertion by the space left after replacing the current selection. A
programmatic value that already exceeds the limit keeps its unselected text. -/
def insertTextLimited (multiline : Bool) (arg : List Char) (t : TextSel) (limit : Nat)
    (inputType : String := "insertText") : TextSel × Option String :=
  let kept := unitsOfIndex t.chars t.start +
    (unitsOfIndex t.chars t.chars.length - unitsOfIndex t.chars t.stop)
  let ins := takeUnits (insertionChars multiline arg) (limit - kept)
  let r := t.replace t.start t.stop ins
  (r, if ins.isEmpty && t.start == t.stop then none else some inputType)

/-- Apply the limit to insertions. Deletion, selection, and command availability keep
using the ordinary editing rules. -/
def textEditWithLimit (multiline : Bool) (command : String) (arg : List Char) (t : TextSel)
    (limit : Option Nat) : Option (TextSel × Option String) :=
  match limit, command with
  | some max, "inserttext" => some (insertTextLimited multiline arg t max)
  | some max, "insertfromdrop" => some (insertTextLimited multiline arg t max "insertFromDrop")
  | some max, "insertlinebreak" =>
    if multiline then some (insertTextLimited true ['\n'] t max "insertLineBreak") else none
  | some max, "insertparagraph" =>
    if multiline then some (insertTextLimited true ['\n'] t max "insertParagraph") else none
  | _, _ => textEdit multiline command arg t

theorem insertTextLimited_ok (multiline : Bool) (arg : List Char) (t : TextSel)
    (limit : Nat) (inputType : String) (h : t.ok) : (insertTextLimited multiline arg t limit inputType).1.ok := by
  exact TextSel.replace_ok _ _ _ _ h.1 h.2

theorem textEditWithLimit_ok (multiline : Bool) (command : String) (arg : List Char)
    (t : TextSel) (limit : Option Nat) (h : t.ok) (r : TextSel × Option String)
    (hr : textEditWithLimit multiline command arg t limit = some r) : r.1.ok := by
  unfold textEditWithLimit at hr
  split at hr
  · cases hr; exact insertTextLimited_ok _ _ _ _ _ h
  · cases hr; exact insertTextLimited_ok _ _ _ _ _ h
  · split at hr
    · cases hr; exact insertTextLimited_ok _ _ _ _ _ h
    · cases hr
  · split at hr
    · cases hr; exact insertTextLimited_ok _ _ _ _ _ h
    · cases hr
  · exact textEdit_ok _ _ _ _ h _ hr

#guard (textEdit true "insertfromdrop" "ab".toList ⟨"xy".toList, 1, 1⟩).map (·.2) == some (some "insertFromDrop")
#guard (textEdit true "insertfromdrop" "ab".toList ⟨"xy".toList, 1, 1⟩).map (·.1.chars) == some "xaby".toList

#guard takeUnits "👨‍👩‍👧‍👦".toList 10 == "👨‍👩‍👧‍".toList
#guard takeUnits "😀X".toList 1 == []
#guard takeUnits "😀X".toList 2 == "😀".toList
#guard insertTextLimited false "😀X".toList ⟨"abcd".toList, 1, 3⟩ 4 ==
  (⟨"a😀d".toList, 2, 2⟩, some "insertText")
#guard insertTextLimited false "X".toList ⟨"abcd".toList, 1, 2⟩ 2 ==
  (⟨"acd".toList, 1, 1⟩, some "insertText")
#guard insertTextLimited false "A".toList ⟨[], 0, 0⟩ 0 == (⟨[], 0, 0⟩, none)
#guard insertTextLimited false "a".toList ⟨"a".toList, 0, 1⟩ 1 ==
  (⟨"a".toList, 1, 1⟩, some "insertText")
#guard insertTextLimited true ['\n'] ⟨"a".toList, 1, 1⟩ 1 "insertLineBreak" ==
  (⟨"a".toList, 1, 1⟩, none)
#guard textEditWithLimit true "insertlinebreak" [] ⟨"a".toList, 1, 1⟩ (some 1) ==
  some (⟨"a".toList, 1, 1⟩, none)
#guard textEditWithLimit false "delete" [] ⟨"abc".toList, 3, 3⟩ (some 1) ==
  some (⟨"ab".toList, 2, 2⟩, some "deleteContentBackward")
#guard insertTextLimited true "a\nbc".toList ⟨[], 0, 0⟩ 3 ==
  (⟨"a\nb".toList, 3, 3⟩, some "insertText")

/-! ## Clipboard and undo history in a text control -/

/-- The undo history of one text control (browsers keep one for each control): the states
before each change (newest first), the states undone, and the value that the last recorded
change left. A value that differs from `last` was changed by another path (a script set
`value`), and then the history is forgotten (WPT
`editing/other/exec-command-with-text-editor.tentative.html`: "Setting value should forget
any transactions"). -/
structure TextHistory where
  undo : List TextSel := []
  redo : List TextSel := []
  last : List Char := []
  deriving Repr, BEq, Inhabited

/-- The most states one control's history keeps. -/
def textHistoryLimit : Nat := 256

/-- A command in a text control with the clipboard (`clip`) and the control's history:
`textEditWithLimit` for the editing commands, and also `copy`, `cut`, `paste`, `undo` and
`redo` (browsers; the WPT file above). `none` when the command is not enabled. Else the
state after it, the `inputType` of its `input` event, the clipboard after it and the
history after it. `copy` and `cut` need a selection that is not empty; `undo` and `redo`
need a state to go back or forward to. The clipboard is the engine's: the host's
pasteboard is not read or written here. -/
def textCommand (multiline : Bool) (command : String) (arg : List Char) (t : TextSel)
    (limit : Option Nat) (clip : List Char) (h0 : TextHistory) :
    Option (TextSel × Option String × List Char × TextHistory) :=
  let h := if h0.last == t.chars then h0 else {}
  let sel := (t.chars.drop t.start).take (t.stop - t.start)
  let record := fun (r : TextSel) =>
    ({ undo := (t :: h.undo).take textHistoryLimit, redo := [], last := r.chars } : TextHistory)
  match command with
  | "copy" => if t.start < t.stop then some (t, none, sel, h) else none
  | "cut" =>
    if t.start < t.stop then
      let r := t.replace t.start t.stop []
      some (r, some "deleteByCut", sel, record r)
    else none
  | "paste" =>
    let r := match textEditWithLimit multiline "inserttext" clip t limit with
      | some (r, _) => r
      | none => t
    if r == t then some (t, none, clip, h) else some (r, some "insertFromPaste", clip, record r)
  | "undo" =>
    match h.undo with
    | p :: rest => some (p, some "historyUndo", clip, { undo := rest, redo := t :: h.redo, last := p.chars })
    | [] => none
  | "redo" =>
    match h.redo with
    | n :: rest => some (n, some "historyRedo", clip, { undo := t :: h.undo, redo := rest, last := n.chars })
    | [] => none
  | _ =>
    match textEditWithLimit multiline command arg t limit with
    | some (r, it) => some (r, it, clip, if it.isSome then record r else h)
    | none => none

/-- Undo after a change. Says: after a change recorded in the history (its state before was
`t`), `undo` gives `t` back, selection included, and keeps the changed state for `redo`.
Does not say: what browsers do with a history that is longer than `textHistoryLimit`. -/
theorem textCommand_undo (m : Bool) (a : List Char) (t r : TextSel) (l : Option Nat)
    (c : List Char) (u : List TextSel) :
    textCommand m "undo" a r l c { undo := t :: u, redo := [], last := r.chars } =
      some (t, some "historyUndo", c, { undo := u, redo := [r], last := t.chars }) := by
  simp [textCommand]

/-- Cut. Says: `cut` of a selection puts the selected characters on the clipboard, removes
them, and records the state before it. Does not say: anything of the host's pasteboard. -/
theorem textCommand_cut (m : Bool) (a : List Char) (t : TextSel) (l : Option Nat)
    (c : List Char) (h : TextHistory) (hs : t.start < t.stop) (hl : h.last = t.chars) :
    textCommand m "cut" a t l c h =
      some (t.replace t.start t.stop [], some "deleteByCut", (t.chars.drop t.start).take (t.stop - t.start),
        { undo := (t :: h.undo).take textHistoryLimit, redo := [], last := (t.replace t.start t.stop []).chars }) := by
  simp [textCommand, hs, hl]

/-- A value set by another path forgets the history: with no recorded state for this
value, `undo` is not enabled. -/
theorem textCommand_undo_forgets (m : Bool) (a : List Char) (t : TextSel) (l : Option Nat)
    (c : List Char) (h : TextHistory) (hl : h.last ≠ t.chars) :
    textCommand m "undo" a t l c h = none := by
  simp [textCommand, hl]

#guard (textCommand false "paste" [] ⟨"ac".toList, 1, 1⟩ none "b".toList {}).map (fun x => (String.ofList x.1.chars, x.1.start, x.2.1)) ==
  some ("abc", 2, some "insertFromPaste")
#guard (textCommand false "copy" [] ⟨"abcd".toList, 3, 3⟩ none [] {}).isNone

end L4Factoidal.DOM.Editing
