import L4Factoidal.Rendering.ClipTheorems
import WebRender
import WebRoute
import WebSelection
import L4Factoidal.Rendering.Smil
import L4Factoidal.HTML.AccessibleTree
import L4Factoidal.Net.TlsSetting
import WebRuntimeSettings
import L4Factoidal.WebAudio.Sound

/-! The browser's own face: tabs, the address bar and its buttons, drawn into the
same scene as the page, so one WebGPU pass draws the window. The default look is flat
(owner, 2026-11-16: the old toolbar looked "like 1993"): light or dark faces, a rounded
address field with a focus ring, and line icons drawn as vector strokes. The older looks stay
as themes: "classic" (NeXT bevels) and "arcade". The default address field uses the host's held monospace face when available.

The host keeps the `Shell` value between calls and sends it back. It makes no
decision here: Lean says what a click, a key or an address means. -/
namespace WebShell
open L4Factoidal

/-- The icon of a tab, as `WebDocument.iconPrepare` gives it: SVG text (`kind` "svg"),
or RGBA pixels in Base64 (`kind` "bitmap"). -/
structure TabIcon where
  kind : String
  width : Nat := 0
  height : Nat := 0
  data : String
  deriving Repr, BEq

structure Tab where
  title : String := ""
  icon : Option TabIcon := none
  deriving Repr, BEq

/-- The address text with its cursor and selection anchor, as an undo step keeps it. -/
structure Snapshot where
  address : String
  cursor : Nat
  anchor : Nat
  deriving Repr, BEq

structure Shell where
  tabs : Array Tab := #[{}]
  active : Nat := 0
  address : String := ""
  cursor : Nat := 0
  /-- The other end of the selection: the text between `anchor` and `cursor` is
  selected. `anchor == cursor` is no selection. -/
  anchor : Nat := 0
  /-- One undo step and one redo step (Command-Z, Shift-Command-Z). -/
  undo : Option Snapshot := none
  redo : Option Snapshot := none
  /-- The last edit typed text: more typed text joins the same undo step. -/
  typing : Bool := false
  focused : Bool := false
  canBack : Bool := false
  canForward : Bool := false
  loading : Bool := false
  loadFailed : Bool := false
  nativeConsole : Bool := false
  /-- Backing pixels for one logical pixel. -/
  scale : Nat := 1
  theme : String := "next"
  pages : Nat := 0
  /-- Which engine runs this page's scripts ("JS BUBBLEPOP", "JS QUICKJS-NG", "JS OFF"), or "". -/
  script : String := ""
  /-- How far the page has moved up, in backing pixels. -/
  scroll : Nat := 0
  /-- The control the pointer is pressed on (`:active`), or "". -/
  pressed : String := ""
  /-- How far the chrome has folded away as the page scrolls down (owner, 2026-11-08), in
  percent: 0 is the full chrome, 100 the strip that shows only the domain. The host sets
  it from the scroll's direction and distance; with the classic UI it stays 0. -/
  collapse : Nat := 0
  /-- The chrome may fold (the classic UI is off): a band then covers the view under the
  strip, so a change of `collapse` needs no new band. -/
  collapsible : Bool := false
  /-- A back or forward swipe under way (WebGesture.hint): −100 .. 100, negative for back. -/
  swipe : Int := 0
  /-- The address menu is open: "Copy address" and "Paste and go" in the navigation row
  (`menuControls`). `edit "menu"` opens it on a focused bar (`opensMenu` says when); an
  edit, a key, typed text or the bar losing the focus closes it. -/
  menu : Bool := false
  /-- The context menu of a press on the page (issue 1031; `openContext`): "" closed, "link"
  for a press on a link, "page" for a press elsewhere on the page. Its items are in the
  navigation row, where the address menu's are (`contextItems`). Any edit, key or typed text
  closes it, as it closes the address menu. -/
  context : String := ""
  /-- The address of the link the context menu is for ("" for the page menu). -/
  contextLink : String := ""
  /-- The page had a selection when the context menu opened: the menu has "Copy". -/
  contextSelection : Bool := false
  /-- The context menu is the touch menu (issue 1473): a list drawn over the page with its
  top left at (`popupX`, `popupY`), window pixels, not buttons in the navigation row
  (`popupShown`). Owner, 2026-12-07: "Lean, so it is portable." -/
  popup : Bool := false
  popupX : Nat := 0
  popupY : Nat := 0
  /-- Boring mode (`WebState.Settings.boringMode`) when the touch menu opened: its labels are
  Safari's (`popupLabel`). -/
  popupBoring : Bool := true
  /-- The touch menu lists the tabs (the tabs control on a touch screen, `openTabsPopup`), not a
  link's items. -/
  popupTabs : Bool := false
  /-- The touch menu is the address field's (issue 1473): "edit" on the focused field (Cut, Copy,
  Paste, Select All, as `fieldEditRows` says), "address" on the field that has not the focus
  (Paste and Go, Copy), "" for a link's menu or the list of tabs. Owner, 2026-12-07: "well I
  can't paste your giant url into the textarea, maybe we should fix that too?" -/
  popupField : String := ""
  /-- The host's facts about the load in flight (issue 1473; `loadPermille`): the facts were
  given, the time since the navigation started, the document's bytes are done, and the
  subresources done. A host that gives none gets WebKit's initial value. -/
  loadKnown : Bool := false
  loadMs : Nat := 0
  loadDocument : Bool := false
  loadDone : Nat := 0
  /-- The box (x, y, w, h, window pixels) of the link under a finger that is down: Safari's tap
  highlight is drawn over it (`linkPressNodes`). -/
  linkPress : Option (Nat × Nat × Nat × Nat) := none
  /-- Find in page (Command-F): the find field is shown in the navigation row. -/
  findOpen : Bool := false
  /-- The text looked for. -/
  find : String := ""
  /-- The find field has the keyboard focus (the address bar then has not). -/
  findFocused : Bool := false
  /-- Matches on the page (`WebSelection.findMatches`), and the current one from 1 (0: none). -/
  findCount : Nat := 0
  findCurrent : Nat := 0
  /-- The system asks for dark colours (`prefers-color-scheme: dark`, as the host reports it).
  The theme "next" (the default setting) then draws dark. -/
  dark : Bool := false
  /-- The host keeps bookmarks (a profile store): the chrome has the bookmark star left of the
  address field (owner, 2026-12-07, issue 1473: "a star icon unfilled vs filled to left of url
  bar representing bookmarking of page"). -/
  bookmarks : Bool := false
  /-- The page shown is bookmarked: the star is filled. The host gives the store's answer
  (`WebState.profileTransaction` action `bookmarked`). -/
  bookmarked : Bool := false
  /-- The host's platform ("ios", "mac", "linux", ...; "" when the host gives none) and Boring
  mode (`WebState.Settings.boringMode`): the progress bar follows the platform's browser with
  Boring mode on (`progressColor`). -/
  platform : String := ""
  boringMode : Bool := true
  /-- The toolbar size of Settings, in percent of the device's chrome (100 to 200; issue
  https://github.com/danbri/factoidal-core/issues/1609): every measure of the chrome is drawn with
  `toolbarUnit`. -/
  toolbarSize : Nat := 100
  /-- The setting "Haptics: on" (issue 1609): a press on a control asks the host for a haptic
  (`pressHaptic`). Off unless the profile says on. -/
  haptics : Bool := false
  deriving Repr, BEq

private structure Theme where
  base : Rendering.Color
  light : Rendering.Color
  dark : Rendering.Color
  ink : Rendering.Color
  well : Rendering.Color
  wellInk : Rendering.Color
  back : Rendering.Color
  muted : Rendering.Color
  accent : Rendering.Color
  coin : Rendering.Color
  /-- Behind selected address text. -/
  selected : Rendering.Color
  /-- Selected address text: the `::selection` colours of the theme (CSS Pseudo-Elements 4 §3.1). -/
  selectedInk : Rendering.Color
  /-- The flat look: no bevels, rounded fields, vector line icons (`flatControlNodes`). -/
  flat : Bool

private def hex (r g b : Nat) : Rendering.Color := ⟨Float.ofNat r/255,Float.ofNat g/255,Float.ofNat b/255⟩
/-- The selection colours of the NeXT theme: those of the page (`WebSelection.highlight`). -/
def selectionBackground : Rendering.Color := WebSelection.selectionBackground
def selectionText : Rendering.Color := WebSelection.selectionText
private def next : Theme :=
  ⟨hex 170 170 170,hex 255 255 255,hex 85 85 85,hex 0 0 0,hex 255 255 255,hex 0 0 0,hex 128 128 128,hex 32 32 32,hex 224 32 138,hex 255 196 0,selectionBackground,selectionText,false⟩
private def arcade : Theme :=
  ⟨hex 34 38 54,hex 84 92 128,hex 10 12 20,hex 216 240 255,hex 10 12 20,hex 120 255 170,hex 20 23 34,hex 150 160 200,hex 57 255 136,hex 255 196 0,hex 57 255 136,hex 10 12 20,false⟩
/-! The flat looks. Fields as in `Theme`: `base` the toolbar and the active tab, `light` the
pressed circle behind a control, `dark` the hairline under the chrome, `well` the address
field, `back` the tab strip, `muted` inactive text and disabled icons, `accent` the focus ring,
the caret and the loading bar, `coin` the small marks of the tab strip. -/
private def light : Theme :=
  ⟨hex 250 251 252,hex 222 227 233,hex 210 215 222,hex 31 35 40,hex 236 239 243,hex 31 35 40,hex 226 230 235,hex 104 112 124,hex 11 87 208,hex 104 112 124,selectionBackground,selectionText,true⟩
private def darkTheme : Theme :=
  ⟨hex 41 44 50,hex 66 71 80,hex 22 24 28,hex 230 233 238,hex 26 28 33,hex 230 233 238,hex 30 32 37,hex 152 161 172,hex 138 180 248,hex 152 161 172,selectionBackground,selectionText,true⟩
/-- The theme of a setting: "light", "dark", "classic" (NeXT grey), "arcade"; anything else,
"next" (the default setting) among them, follows the system: dark when the host says so. -/
private def themeOf (s : Shell) : Theme :=
  match s.theme with
  | "arcade" => arcade
  | "classic" => next
  | "light" => light
  | "dark" => darkTheme
  | _ => if s.dark then darkTheme else light

/-! ### Toolbar size (issue 1609)

Owner, 2026-12-09: "navigation bar at page top is slightly too small for my screen(s), both moto
and ios. In settings can we have a size slider after the similar one for fonts?" Every measure of
the chrome is a whole number of chrome pixels, and a chrome pixel is a whole number of backing
pixels (`unit`): the bitmap lettering and the 1-pixel lines stay sharp. So the size is rounded to
a whole number of backing pixels for each chrome pixel, and Settings offers one step for each
whole number from the device scale to two times it (`toolbarSteps`). -/

/-- A toolbar size as stored: 100 to 200 percent. -/
def toolbarSizeSetting (n : Nat) : Nat := max 100 (min 200 n)

/-- Backing pixels for one chrome pixel, at device scale `scale` and toolbar size `size`
percent: the nearest whole number (a half goes up), at least 1. -/
def toolbarUnit (scale size : Nat) : Nat := max 1 ((max 1 scale * toolbarSizeSetting size + 50) / 100)

/-- The steps of the Settings item at device scale `scale`, in percent: one for each whole
chrome pixel from `scale` to `2 * scale` (scale 3: 100, 133, 166, 200; scale 2: 100, 150, 200). -/
def toolbarSteps (scale : Nat) : List Nat :=
  let d := max 1 scale
  (List.range (d+1)).map fun k => (d+k)*100/d

/-- The size that the chrome is drawn at, in percent of the device scale. -/
def toolbarShown (scale size : Nat) : Nat := toolbarUnit scale size * 100 / max 1 scale

/-- The state label of the toolbar size (the form "name: value", owner, 2026-12-03). -/
def toolbarSizeLabel (n : Nat) : String := s!"Toolbar size: {n}%"

#guard toolbarSteps 3 == [100, 133, 166, 200] && toolbarSteps 2 == [100, 150, 200] && toolbarSteps 1 == [100, 200]
#guard (toolbarSteps 3).map (toolbarUnit 3) == [3, 4, 5, 6] && (toolbarSteps 2).map (toolbarUnit 2) == [2, 3, 4]
#guard toolbarUnit 3 100 == 3 && toolbarUnit 3 0 == 3 && toolbarUnit 3 999 == 6 && toolbarUnit 0 100 == 1
#guard (toolbarSteps 3).map (toolbarShown 3) == [100, 133, 166, 200] && toolbarShown 2 133 == 150

/-- Kind: presentation.
Says: at toolbar size 100 the chrome pixel is the device scale (no change from before issue 1609).
Does not say: which size a person finds right for a screen. -/
theorem toolbarUnit_default (scale : Nat) (h : 0 < scale) : toolbarUnit scale 100 = scale := by
  have e1 : toolbarSizeSetting 100 = 100 := by decide
  have e2 : max 1 scale = scale := by omega
  simp only [toolbarUnit, e1, e2]
  omega

/-- Kind: presentation.
Says: a larger toolbar size never draws a smaller chrome pixel.
Does not say: that two different sizes draw different chrome pixels (they are rounded). -/
theorem toolbarUnit_mono (scale : Nat) {a b : Nat} (h : a ≤ b) : toolbarUnit scale a ≤ toolbarUnit scale b := by
  unfold toolbarUnit
  have hs : toolbarSizeSetting a ≤ toolbarSizeSetting b := by unfold toolbarSizeSetting; omega
  have hm := Nat.mul_le_mul_left (max 1 scale) hs
  have hd := Nat.div_le_div_right (c := 100) (Nat.add_le_add_right hm 50)
  omega

#print axioms toolbarUnit_default
#print axioms toolbarUnit_mono

/-! ### Measures, in backing pixels -/

private def unit (s : Shell) : Nat := toolbarUnit s.scale s.toolbarSize
/-- One lettering pixel: 2 backing pixels at scale 1, 3 at scale 2. -/
private def dot (s : Shell) : Nat := (3*unit s+1)/2
private def narrow (s : Shell) (width : Nat) : Bool := width/unit s < 560
private def tabRow (s : Shell) (width : Nat) : Nat := if narrow s width then 0 else 26*unit s
private def navRow (s : Shell) : Nat := 36*unit s
private def edge (s : Shell) : Nat := 3*unit s
/-- The full chrome, as the classic UI always has it. The layout reads this one, so a
change of `collapse` lays nothing out again (`WebDocument.layoutTop_collapse`). -/
def fullHeight (s : Shell) (width : Nat) : Nat := tabRow s width+navRow s+edge s
/-- One lettering pixel of the folded strip: two thirds of `dot`. -/
private def smallDot (s : Shell) : Nat := max 1 (dot s*2/3)
/-- The folded chrome: one line of small lettering, and the edge. -/
def stripHeight (s : Shell) : Nat := 7*smallDot s+8*unit s+edge s
/-- `a` moved towards `b` by `p` percent (`p ≤ 100`), in whole pixels. -/
def lerp (a b p : Nat) : Nat := if a ≤ b then a+(b-a)*p/100 else a-(a-b)*p/100
/-- The chrome's height on screen: from `fullHeight` at collapse 0 to the strip at 100,
in proportion. -/
def height (s : Shell) (width : Nat) : Nat :=
  let full := fullHeight s width
  full-(full-min full (stripHeight s))*min 100 s.collapse/100

/-- Kind: presentation. Loading feedback and load errors do not resize the page. -/
theorem height_navigation_feedback (s : Shell) (width : Nat) (loading failed : Bool) :
    height {s with loading, loadFailed := failed} width = height s width := rfl

theorem height_classic (s : Shell) (width : Nat) (h : s.collapse = 0) : height s width = fullHeight s width := by
  simp [height,h]

/-- The fold over plain numbers: `F` rows unfolded, `D` rows that fold away, `c` percent. -/
private theorem fold_part_le (D c : Nat) : D*min 100 c/100 ≤ D := by
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm 100]
  exact Nat.mul_le_mul_left D (Nat.min_le_left 100 c)

private theorem fold_antitone (F D : Nat) {a b : Nat} (le : a ≤ b) : F-D*min 100 b/100 ≤ F-D*min 100 a/100 := by
  have : D*min 100 a/100 ≤ D*min 100 b/100 := Nat.div_le_div_right (Nat.mul_le_mul_left D (by omega))
  omega

theorem height_le_full (s : Shell) (width : Nat) : height s width ≤ fullHeight s width :=
  Nat.sub_le _ _

/-- The chrome never folds smaller than the strip (or the full chrome, if that is smaller). -/
theorem strip_le_height (s : Shell) (width : Nat) : min (fullHeight s width) (stripHeight s) ≤ height s width := by
  have part := fold_part_le (fullHeight s width-min (fullHeight s width) (stripHeight s)) s.collapse
  have : min (fullHeight s width) (stripHeight s) ≤ fullHeight s width := Nat.min_le_left _ _
  show min (fullHeight s width) (stripHeight s) ≤
    fullHeight s width-(fullHeight s width-min (fullHeight s width) (stripHeight s))*min 100 s.collapse/100
  omega

/-- Folding further never makes the chrome taller: the height falls as `collapse` rises. -/
theorem height_antitone (s : Shell) (width : Nat) {a b : Nat} (le : a ≤ b) :
    height {s with collapse := b} width ≤ height {s with collapse := a} width :=
  fold_antitone (fullHeight s width) (fullHeight s width-min (fullHeight s width) (stripHeight s)) le

/-- The full chrome does not read the collapse or the scroll. -/
theorem fullHeight_collapse (s : Shell) (collapse scroll width : Nat) :
    fullHeight {s with collapse,scroll} width = fullHeight s width := rfl

private structure Box where
  name : String
  x : Nat
  y : Nat
  w : Nat
  h : Nat

/-! ### The address menu

On a phone there is no menu bar and no keyboard shortcut, so the address bar has its own
two buttons: "Copy address" copies the whole address, "Paste and go" goes to the address
on the clipboard. They are in the navigation row, right of the address bar, while
`Shell.menu` is set and the chrome is not folded. -/

/-- The controls of the address menu, left to right. -/
def menuControls : List String := ["copyAddress","pasteGo"]

def menuLabel : String → String
  | "copyAddress" => "Copy address"
  | "pasteGo" => "Paste and go"
  | "openLinkTab" => "Open link in new tab"
  | "copyLink" => "Copy link address"
  | "menuBack" => "Back"
  | "menuForward" => "Forward"
  | "menuReload" => "Reload"
  | "menuSource" => "View source"
  | "menuCopy" => "Copy"
  | _ => ""

/-! ### The context menu (issue 1031)

A right click, or Control-click on macOS (`linkGesture` answers "menu"), on the page opens a
context menu, as in Chrome, Firefox and Safari. Its items are drawn and pressed as the address
menu's buttons are, in the navigation row. On a link: "Open link in new tab" and "Copy link
address". Elsewhere on the page: Back, Forward, Reload and View source. Both have "Copy" when
the page has a selection. The host sends the link under the press, from the frame on screen,
and whether there is a selection; it decides nothing. -/

/-- The items of an open context menu, left to right; empty when it is closed. -/
def contextItems (s : Shell) : List String :=
  let copy := if s.contextSelection then ["menuCopy"] else []
  match s.context with
  | "link" => ["openLinkTab","copyLink"] ++ copy
  | "page" => ["menuBack","menuForward","menuReload","menuSource"] ++ copy
  | _ => []

/-- Every name a menu button can have. -/
def menuItemNames : List String :=
  menuControls ++ ["openLinkTab","copyLink","menuBack","menuForward","menuReload","menuSource","menuCopy"]

/-- The buttons of the open menu, left to right: the context menu's, else the address menu's. -/
def menuItems (s : Shell) : List String :=
  if s.context != "" then contextItems s else if s.menu then menuControls else []

/-- The menu is drawn: open, and the chrome full. -/
def menuShown (s : Shell) : Bool := (s.menu || (s.context != "" && !s.popup)) && s.collapse == 0

/-- Open the context menu for a press on the page: on `link` when the press is on one, else
the page menu. It closes the address menu and leaves the focus as it is. -/
def Shell.openContext (s : Shell) (link : Option String) (selection : Bool) : Shell :=
  {s with menu := false, context := if link.isSome then "link" else "page",
          contextLink := link.getD "", contextSelection := selection}

/-- A press on a link opens the link menu, and a press elsewhere the page menu. -/
theorem openContext_link (s : Shell) (href : String) (selection : Bool) :
    contextItems (s.openContext (some href) selection) =
      ["openLinkTab","copyLink"] ++ (if selection then ["menuCopy"] else []) := by
  simp [Shell.openContext, contextItems]

theorem openContext_page (s : Shell) (selection : Bool) :
    contextItems (s.openContext none selection) =
      ["menuBack","menuForward","menuReload","menuSource"] ++ (if selection then ["menuCopy"] else []) := by
  simp [Shell.openContext, contextItems]

/-- "Copy" is in the context menu exactly when the page had a selection. -/
theorem openContext_copy (s : Shell) (link : Option String) (selection : Bool) :
    (contextItems (s.openContext link selection)).contains "menuCopy" = selection := by
  cases link <;> cases selection <;> simp [Shell.openContext, contextItems]

/-- Whether a press opens the address menu. `how` is "tap" (a press), "hold" (a long press,
`WebGesture.hold`) or "context" (a right click); `touch` says a finger made it. A long press
or a right click on the address bar opens it, and so does a tap on it with a finger, since a
touch screen has no other way to copy or paste. -/
def opensMenu (control : Option String) (how : String) (touch : Bool) : Bool :=
  control == some "address" && (how == "hold" || how == "context" || (how == "tap" && touch))

theorem opensMenu_address {control : Option String} {how : String} {touch : Bool}
    (h : opensMenu control how touch = true) : control = some "address" := by
  unfold opensMenu at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- A mouse click (no finger, no hold, no right click) never opens the menu. -/
theorem click_never_opens (control : Option String) : opensMenu control "tap" false = false := by
  simp [opensMenu]

/-- What a press on the page does, from the button (0 primary, 1 secondary, 2 middle), the
modifier bits of `native_window.m` and `native_window_linux.c` (1 Shift, 2 Command, 4 Option,
8 Control) and the platform ("mac" or "other"). Issue 1031; the rules are those Chrome, Firefox
and Safari share:

- secondary button: the context menu;
- macOS, Control with the primary button: the context menu;
- middle button: a new tab in the background, in front with Shift;
- primary button with Command (macOS) or Control (other systems): a new tab in the background,
  in front with Shift;
- else the press is a normal one ("follow").

The answer is one of "follow", "backgroundTab", "foregroundTab", "menu". -/
def linkGesture (platform : String) (button modifiers : Nat) : String :=
  let shift := modifiers.testBit 0
  let command := modifiers.testBit 1
  let control := modifiers.testBit 3
  let mac := platform == "mac"
  let tab := if shift then "foregroundTab" else "backgroundTab"
  if button == 1 then "menu"
  else if button == 2 then tab
  else if mac && control then "menu"
  else if (if mac then command else control) then tab
  else "follow"

/-- A press with no modifier and the primary button is a normal press, on every platform. -/
theorem linkGesture_plain (platform : String) : linkGesture platform 0 0 = "follow" := by
  simp [linkGesture]

/-- Command-click on macOS opens a background tab; Shift-Command-click a tab in front. -/
example : linkGesture "mac" 0 2 = "backgroundTab" := by decide
example : linkGesture "mac" 0 3 = "foregroundTab" := by decide
/-- Control-click on macOS is the context menu; on other systems it opens a background tab. -/
example : linkGesture "mac" 0 8 = "menu" := by decide
example : linkGesture "other" 0 8 = "backgroundTab" := by decide
/-- The middle button opens a background tab; the secondary button the menu. -/
example : linkGesture "other" 2 0 = "backgroundTab" := by decide
example : linkGesture "mac" 1 0 = "menu" := by decide

private def tabWidth (s : Shell) (width : Nat) : Nat :=
  let room := width-(90*unit s)
  min (180*unit s) (room/max 1 s.tabs.size)

/-- A menu button: its label and 6 lettering pixels of margin on each side. -/
private def menuButtonWidth (s : Shell) (size : Nat) (name : String) : Nat :=
  (menuLabel name).length*6*size+12*unit s

/-! ### The touch menu (issue 1473)

A long press on a link on a touch screen opens a menu that Lean draws over the page, near the
press: the link's address as its title, then one row for each item. With boring mode on (the
default) it follows Safari on iOS: the context menu of a link with no preview is a rounded list
with the link's address as its title and the items "Open", "Open in New Tab", "Copy Link" and
"Share..." (Apple Human Interface Guidelines, "Context menus"; UIKit `UIContextMenuInteraction`,
whose `UIMenu` title is the URL when no preview is shown). A tap on a row does its item; a tap
anywhere else, the chrome included, closes the menu, and so does Escape. While the menu is shown
no tap reaches the page (`hit_popup`). The host passes the press and the taps and does the
platform part of an item (the pasteboard, the share sheet); it draws nothing. Owner,
2026-12-07: "Lean, so it is portable. We can do more native later." -/

/-- The items of the touch menu, top to bottom. -/
def popupItems : List String := ["popupOpen","popupOpenTab","popupCopy","popupShare"]

/-- The label of an item: Safari's with boring mode on, our own with it off. -/
def popupLabel (boring : Bool) (name : String) : String :=
  match boring, name with
  | true, "popupOpen" => "Open"
  | true, "popupOpenTab" => "Open in New Tab"
  | true, "popupCopy" => "Copy Link"
  | true, "popupShare" => "Share..."
  | false, "popupOpen" => "Open link"
  | false, "popupOpenTab" => "Open link in new tab"
  | false, "popupCopy" => "Copy link address"
  | false, "popupShare" => "Share link"
  -- The address field's menus: UIKit's edit menu and Safari's address menu with boring mode on.
  | _, "fieldCut" => "Cut"
  | _, "fieldCopy" => "Copy"
  | _, "fieldPaste" => "Paste"
  | true, "fieldSelectAll" => "Select All"
  | false, "fieldSelectAll" => "Select all"
  | true, "popupPasteGo" => "Paste and Go"
  | false, "popupPasteGo" => "Paste and go"
  | true, "popupCopyAddress" => "Copy"
  -- The edit menu of a text control of the page (issue 1518): UIKit's labels.
  | _, "pagePaste" => "Paste"
  | true, "pageSelectAll" => "Select All"
  | false, "pageSelectAll" => "Select all"
  | false, "popupCopyAddress" => "Copy address"
  | _, _ => ""

/-- The touch menu is shown: open on a link, on the list of tabs, on the address field, or on a
text control of the page. -/
def popupShown (s : Shell) : Bool :=
  s.popup && (s.popupTabs || s.popupField != "" || (s.context == "link" && !s.contextLink.isEmpty))

/-- The rows of the edit menu of the focused address field, as UIKit's edit menu gives them for
a text field: with a selection, Cut, Copy and Paste, then Select All when not all is selected;
with a caret, Select All when the field has text, then Paste. -/
def fieldEditRows (s : Shell) : List String :=
  let lo := min s.anchor s.cursor
  let hi := max s.anchor s.cursor
  let all := lo == 0 && hi == s.address.length
  if lo < hi then ["fieldCut","fieldCopy","fieldPaste"] ++ (if all then [] else ["fieldSelectAll"])
  else (if s.address.isEmpty then [] else ["fieldSelectAll"]) ++ ["fieldPaste"]

/-- The rows of the address menu of the field that has not the focus: Safari's long press on
its address field. -/
def fieldAddressRows : List String := ["popupPasteGo","popupCopyAddress"]

/-- The rows of the edit menu of a text control of the page that has the focus (issue 1518), as
UIKit's edit menu gives them for a text field with a caret: Select All, then Paste. The shell does
not hold the control's value or selection (the page's script session does), so Cut and Copy are
not offered: https://github.com/danbri/factoidal-core/issues/1518. -/
def pageEditRows : List String := ["pageSelectAll","pagePaste"]

/-- What a row of an address field menu asks: ("edit", the `edit` action) for Cut, Copy and
Select All; ("paste", "paste" or "pasteGo"), for which the host reads its pasteboard and gives
the text back (`Shell.edit`); ("copy", "") for Copy of the whole address (`copyText`). A row of
the page control's menu asks ("pageEdit", "paste" or "selectAll"): the host reads its pasteboard
and types the text into the page's focused control, or sends it Select All. -/
def fieldAction : String → Option (String × String)
  | "pagePaste" => some ("pageEdit","paste")
  | "pageSelectAll" => some ("pageEdit","selectAll")
  | "fieldCut" => some ("edit","cut")
  | "fieldCopy" => some ("edit","copy")
  | "fieldSelectAll" => some ("edit","selectAll")
  | "fieldPaste" => some ("paste","paste")
  | "popupPasteGo" => some ("paste","pasteGo")
  | "popupCopyAddress" => some ("copy","")
  | _ => none

/-- The most tabs that the list of tabs shows, so that the menu stays on a phone's screen. -/
def popupTabRows : Nat := 10

/-- The rows of the shown menu, top to bottom: a link's items, or (the list of tabs) one row
for each tab up to `popupTabRows`, then "New tab" and "Close this tab", as the UIKit sheet of
the tabs control had them before (issue 1473). -/
def popupRows (s : Shell) : List String :=
  if s.popupTabs then
    ((List.range (min s.tabs.size popupTabRows)).map fun i => s!"popupTab:{i}") ++ ["popupNewTab","popupCloseTab"]
  else if s.popupField == "edit" then fieldEditRows s
  else if s.popupField == "address" then fieldAddressRows
  else if s.popupField == "page" then pageEditRows
  else popupItems

/-- The tab control of a row of the list of tabs (`WebHistory.controlTabChange`): select tab
`i`, open a tab, or close the tab shown. -/
def popupTabControl (s : Shell) (name : String) : Option String :=
  match name.splitOn ":" with
  | ["popupTab", i] => some s!"tab:{i}"
  | ["popupNewTab"] => some "newTab"
  | ["popupCloseTab"] => some s!"close:{s.active}"
  | _ => none

/-- The label of a row of the shown menu. A tab row is the tab's title ("New tab" with none),
with "Shown: " before the tab on screen (a state label, rule of 2026-12-03). -/
def popupRowLabel (s : Shell) (name : String) : String :=
  match name.splitOn ":" with
  | ["popupTab", i] =>
    let n := i.toNat?.getD 0
    let title := (s.tabs[n]?.map (·.title)).getD ""
    let title := if title.isEmpty then (if s.popupBoring then "New Tab" else "New tab") else title
    if n == s.active then "Shown: " ++ title else title
  | ["popupNewTab"] => if s.popupBoring then "New Tab" else "New tab"
  | ["popupCloseTab"] => if s.popupBoring then "Close This Tab" else "Close this tab"
  | _ => popupLabel s.popupBoring name

/-- What an item asks for the link: "open" (in this tab), "openTab", "copy" (the host's
pasteboard), "share" (the host's share sheet). -/
def popupAction : String → Option String
  | "popupOpen" => some "open"
  | "popupOpenTab" => some "openTab"
  | "popupCopy" => some "copy"
  | "popupShare" => some "share"
  | _ => none

private def popupWidth (s : Shell) (width : Nat) : Nat := min (270*unit s) (width-min width (32*unit s))
/-- The edit menu has no title, as UIKit's has none. -/
private def popupTitleHeight (s : Shell) : Nat := if s.popupField == "edit" || s.popupField == "page" then 0 else 36*unit s
private def popupRowHeight (s : Shell) : Nat := 44*unit s
/-- The touch menu's height: the title and the rows. -/
def popupHeight (s : Shell) : Nat := popupTitleHeight s+(popupRows s).length*popupRowHeight s

/-- Where the menu's top left goes for a press at (`x`, `y`) in a window `width` × `rows`: centred
across on the press and 16 logical pixels inside the window; below the press when it fits, else
above it, and never over the chrome. -/
def popupPlace (s : Shell) (width rows x y : Nat) : Nat × Nat :=
  let u := unit s
  let w := popupWidth s width
  let h := popupHeight s
  let margin := 16*u
  let left := min (width-min width (w+margin)) (max margin (x-min x (w/2)))
  let below := y+16*u
  let top := height s width+8*u
  (left,if below+h+margin ≤ rows then below else max top (y-min y (h+16*u)))

/-- A long press at (`x`, `y`) opens the touch menu: on a link, on the page's part of the window. -/
def popupAccepts (s : Shell) (link : Option String) (width rows x y : Nat) : Bool :=
  link.any (!·.isEmpty) && x < width && y < rows && y ≥ height s width

/-- Open the touch menu for `link` at a press at (`x`, `y`). -/
def Shell.openPopup (s : Shell) (link : String) (boring : Bool) (width rows x y : Nat) : Shell :=
  let opened := {s.openContext (some link) false with popup := true, popupBoring := boring}
  let (px,py) := popupPlace opened width rows x y
  {opened with popupX := px, popupY := py}

/-- Open the touch menu on the list of tabs: under the chrome, at the window's right, where the
tabs control is. -/
def Shell.openTabsPopup (s : Shell) (boring : Bool) (width rows : Nat) : Shell :=
  let closed : Shell := {s with menu := false, context := "", popupField := "", contextLink := "", contextSelection := false}
  let opened : Shell := {closed with popup := true, popupTabs := true, popupBoring := boring}
  let top := height opened width
  let (px,py) := popupPlace opened width rows width (top-min top (8*unit s))
  {opened with popupX := px, popupY := py}

/-- A long press at (`x`, `y`) on the address field opens its touch menu (not on a menu that is
shown, not on a folded chrome). -/
def fieldPopupAccepts (s : Shell) (control : Option String) : Bool :=
  control == some "address" && !popupShown s && s.collapse == 0

/-- Open the address field's touch menu for a press at `x`: the edit menu on the focused field,
else the address menu. It is placed under the chrome, centred across on the press. -/
def Shell.openFieldPopup (s : Shell) (boring : Bool) (width x : Nat) : Shell :=
  let kind := if s.focused then "edit" else "address"
  let closed : Shell := {s with menu := false, context := "", contextLink := "", contextSelection := false}
  let opened : Shell := {closed with popup := true, popupTabs := false, popupField := kind, popupBoring := boring}
  let u := unit s
  let w := popupWidth opened width
  let margin := 16*u
  let left := min (width-min width (w+margin)) (max margin (x-min x (w/2)))
  {opened with popupX := left, popupY := height opened width+8*u}

/-- A long press at (`x`, `y`) on the page's part of the window while a text control of the page
has the focus (`textEntry` of the last script turn, a fact the host gives) opens that control's
edit menu (issue 1518), not on a shown menu. -/
def pagePopupAccepts (s : Shell) (textEntry : Bool) (width rows x y : Nat) : Bool :=
  textEntry && !popupShown s && x < width && y < rows && y ≥ height s width

/-- Open the edit menu of the page's focused text control near a press at (`x`, `y`). -/
def Shell.openPagePopup (s : Shell) (boring : Bool) (width rows x y : Nat) : Shell :=
  let closed : Shell := {s with menu := false, context := "", contextLink := "", contextSelection := false}
  let opened : Shell := {closed with popup := true, popupTabs := false, popupField := "page", popupBoring := boring}
  let (px,py) := popupPlace opened width rows x y
  {opened with popupX := px, popupY := py}

/-- Close the touch menu. -/
def Shell.closePopup (s : Shell) : Shell :=
  {s with popup := false, popupTabs := false, context := "", popupField := "", contextLink := "", contextSelection := false}

theorem closePopup_shown (s : Shell) : popupShown s.closePopup = false := by
  simp [Shell.closePopup, popupShown]

/-- The menu's rows, top to bottom: its title, then each item, as (name, x, y, w, h) in window
pixels. Drawing and hit testing both read this. -/
def popupBoxes (s : Shell) (width : Nat) : List (String × Nat × Nat × Nat × Nat) :=
  let w := popupWidth s width
  ("popupTitle",s.popupX,s.popupY,w,popupTitleHeight s) ::
    (popupRows s).zipIdx.map fun (name,i) =>
      (name,s.popupX,s.popupY+popupTitleHeight s+i*popupRowHeight s,w,popupRowHeight s)

/-- The row under a point of the shown menu, else "popupOutside". -/
def popupHit (s : Shell) (width x y : Nat) : String :=
  match (popupBoxes s width).find? (fun (_,bx,by_,bw,bh) => x ≥ bx && x < bx+bw && y ≥ by_ && y < by_+bh) with
  | some (name,_) => name
  | none => "popupOutside"

/-- The title: the link's address, cut at its end with ".." to the menu's width; "Tabs" for
the list of tabs. -/
def popupTitle (s : Shell) (width : Nat) : String :=
  if s.popupTabs then "Tabs" else
  if s.popupField == "edit" || s.popupField == "page" then "" else
  let text := if s.popupField == "address" then s.address else s.contextLink
  let w := popupWidth s width
  let room := (w-min w (32*unit s))/(6*smallDot s)
  if text.length ≤ room then text
  else String.ofList (text.toList.take (room-min room 2)) ++ ".."

/-- The lettering size of the menu: the bar's, or the folded strip's smaller one when the
buttons would leave the address bar less than 80 logical pixels. -/
private def menuSize (s : Shell) (width : Nat) : Nat :=
  let u := unit s
  let items := menuItems s
  let need := (items.map (menuButtonWidth s (dot s))).sum+(2*(items.length-1)+4+4+4)*u+80*u
  if width ≥ need then dot s else smallDot s

/-- Every control and where it is. Drawing and hit testing both read this. -/
private def boxes (s : Shell) (width : Nat) : List Box := Id.run do
  let u := unit s
  let top := tabRow s width
  let button := 28*u
  let pad := 4*u
  let by_ := top+pad
  let mut out : List Box := []
  if !narrow s width then
    let w := tabWidth s width
    for i in [:s.tabs.size] do
      out := out ++ [⟨s!"tab:{i}",2*u+i*w,3*u,w-2*u,top-3*u⟩]
      if s.tabs.size > 1 then
        out := out ++ [⟨s!"close:{i}",2*u+i*w+w-20*u,6*u,16*u,top-11*u⟩]
    out := out ++ [⟨"newTab",2*u+s.tabs.size*w,4*u,22*u,top-7*u⟩]
  let mut x := pad
  out := out ++ [⟨"back",x,by_,button,button⟩]
  x := x+button+2*u
  if !narrow s width then
    out := out ++ [⟨"forward",x,by_,button,button⟩]
    x := x+button+2*u
  out := out ++ [⟨"reload",x,by_,button,button⟩]
  x := x+button+2*u
  if !narrow s width then
    out := out ++ [⟨"home",x,by_,button,button⟩]
    x := x+button+2*u
  if s.bookmarks then
    out := out ++ [⟨"bookmark",x,by_,button,button⟩]
    x := x+button+2*u
  x := x+4*u
  if menuShown s then
    -- The menu's buttons take the right of the row; on a narrow window the bar starts at
    -- the left edge, so it keeps room for the end of the address.
    let size := menuSize s width
    -- Right to left from the row's right edge, 2 logical pixels apart.
    let mut right := width-min width pad
    let mut items : List Box := []
    for name in (menuItems s).reverse do
      let w := menuButtonWidth s size name
      let at_ := right-min right w
      items := ⟨name,at_,by_,w,button⟩ :: items
      right := at_-min at_ (2*u)
    let firstX := (items.head?.map (·.x)).getD right
    let left := if narrow s width then pad else x
    let kept := if narrow s width then out.filter (fun b => b.name != "back" && b.name != "reload" && b.name != "bookmark") else out
    return kept ++ [⟨"address",left,by_,firstX-min firstX (left+4*u),button⟩] ++ items
  let showConsole := s.nativeConsole && width/u >= 320
  let tail := 2*button+8*u+pad+(if showConsole then button+2*u else 0)
  -- The find field takes up to 240 logical pixels of the bar's right, at most half of it.
  let room := width-min width (x+tail)
  let findW := if s.findOpen then min (240*u) (room/2) else 0
  out := out ++ [⟨"address",x,by_,room-findW,button⟩]
  if s.findOpen then out := out ++ [⟨"find",x+room-findW+2*u,by_,findW-min findW (2*u),button⟩]
  if showConsole then out := out ++ [⟨"console",width-pad-3*button-4*u,by_,button,button⟩]
  out := out ++ [⟨if narrow s width then "tabs" else "source",width-pad-2*button-2*u,by_,button,button⟩]
  out := out ++ [⟨"settings",width-pad-button,by_,button,button⟩]
  return out

/-- The icon of a control: the bookmark control is the outline star, or the filled star when
the page is bookmarked. -/
def starShape (s : Shell) (name : String) : String :=
  if name == "bookmark" then (if s.bookmarked then "starFilled" else "star") else name

/-- What a press on the bookmark star does: keep the page, or remove its bookmark. -/
def bookmarkAction (s : Shell) : String := if s.bookmarked then "unbookmark" else "bookmark"

/-- On a touch platform (iOS) the tabs control opens the list of tabs, as on a phone browser;
in a narrow desktop window it selects the next tab (`WebHistory.controlTabChange`). -/
def tabsControlOpensList (platform : String) : Bool := platform == "ios"

private def Box.contains (b : Box) (x y : Nat) : Bool :=
  x >= b.x && x < b.x+b.w && y >= b.y && y < b.y+b.h

/-- A control that is drawn pressed while the pointer is down on it. -/
def pressable (s : Shell) (name : String) : Bool :=
  match name.splitOn ":" with
  | ["back"] => s.canBack
  | ["forward"] => s.canForward
  | ["reload"] | ["home"] | ["source"] | ["console"] | ["settings"] | ["newTab"] | ["tabs"] | ["close",_] => true
  | ["bookmark"] => s.bookmarks
  | ["copyAddress"] | ["pasteGo"] => s.menu && s.context == ""
  | ["popupOpen"] | ["popupOpenTab"] | ["popupCopy"] | ["popupShare"] => popupShown s && !s.popupTabs && s.popupField == ""
  | ["fieldCut"] | ["fieldCopy"] | ["fieldPaste"] | ["fieldSelectAll"] | ["popupPasteGo"] | ["popupCopyAddress"]
  | ["pagePaste"] | ["pageSelectAll"] =>
    popupShown s && (popupRows s).contains name
  | ["popupTab",_] | ["popupNewTab"] | ["popupCloseTab"] => popupShown s && s.popupTabs
  | ["menuBack"] => (contextItems s).contains "menuBack" && s.canBack
  | ["menuForward"] => (contextItems s).contains "menuForward" && s.canForward
  | [name] => (contextItems s).contains name
  | _ => false

/-- The box of a pressable control: `(x,y,w,h)` in window pixels. -/
def pressBox (s : Shell) (width : Nat) (name : String) : Option (Nat × Nat × Nat × Nat) :=
  if !pressable s name then none else
  ((boxes s width).find? (·.name == name)).map fun b => (b.x,b.y,b.w,b.h)

/-- The control under a point; none means the page. Close wins over its tab. -/
def hit (s : Shell) (width x y : Nat) : Option String :=
  -- The touch menu takes every tap while it is shown.
  if popupShown s then some (popupHit s width x y) else
  if y >= height s width then none else
  -- A folded chrome has one control: a tap unfolds it, as on a phone.
  if s.collapse > 0 then some "expand" else
  match ((boxes s width).filter (·.contains x y)).getLast? with
  | some box => some box.name
  | none => some "chrome"

/-- Kind: invariant. Says: while the touch menu is shown, every point of the window is a control
of the menu (a row, the title or "popupOutside"), so no tap reaches the page or the chrome
behind it. Does not say: where the menu is drawn; that is `popupBoxes`. -/
theorem hit_popup (s : Shell) (width x y : Nat) (h : popupShown s = true) :
    hit s width x y = some (popupHit s width x y) := by
  simp [hit, h]

#print axioms hit_popup

/-- The existing Reload box acts as Stop while the selected tab is loading. -/
def navigationControl (s : Shell) (control : Option String) : String :=
  if control == some "reload" && s.loading then "stop" else ""

#guard navigationControl {loading := true} (hit {loading := true} 800 68 36) == "stop"
#guard navigationControl {} (some "reload") == ""

/-! ### The chrome for assistive technology

The controls are drawn, and most are icons, so a screen reader is given them in words: a
toolbar, and below it each control of `boxes` with a role, a name, its state and its box in
window pixels (`HTML.AccessibleTree.Entry`, as the page's own tree). A press on one is a
press at its box, which `hit` answers as for a pointer. -/

/-- The name of a control in words. -/
def controlLabel (s : Shell) (name : String) : String :=
  let title := fun (i : String) => match i.toNat? with
    | some n => match s.tabs[n]? with
      | some tab => if tab.title.isEmpty then s!"Tab {n + 1}" else tab.title
      | none => s!"Tab {n + 1}"
    | none => "Tab"
  match name.splitOn ":" with
  | ["back"] => "Back"
  | ["forward"] => "Forward"
  | ["reload"] => if s.loading then "Stop loading" else "Reload"
  | ["home"] => "Home"
  | ["address"] => "Address"
  | ["find"] => "Find in page"
  | ["source"] => "View source"
  | ["console"] => "Console"
  | ["tabs"] => "Tabs"
  | ["settings"] => "Settings"
  | ["bookmark"] => if s.bookmarked then "Remove bookmark" else "Bookmark this page"
  | ["newTab"] => "New tab"
  | ["expand"] => "Show toolbar"
  | ["tab", i] => title i
  | ["close", i] => "Close " ++ title i
  | _ => menuLabel name

/-- The chrome's accessibility entries, numbered from `base`: the toolbar, then its controls
left to right, top to bottom. A folded chrome is one button that unfolds it. -/
def accessible (s : Shell) (width base : Nat) : List HTML.AccessibleTree.Entry :=
  let rect := fun (x y w h : Nat) => some (⟨Int.ofNat x, Int.ofNat y, w, h⟩ : HTML.AccessibleTree.Rect)
  let bar : HTML.AccessibleTree.Entry :=
    { depth := 0, id := base, role := "toolbar", name := "Browser toolbar", box := rect 0 0 width (height s width) }
  if s.collapse > 0 then
    [bar, { depth := 1, id := base + 1, role := "button", name := controlLabel s "expand", focusable := true,
            box := rect 0 0 width (height s width) }]
  else
    bar :: (boxes s width).zipIdx.map fun (b, i) =>
      let kind := (b.name.splitOn ":").headD ""
      let label := controlLabel s b.name
      let box := rect b.x b.y b.w b.h
      if kind == "address" || kind == "find" then
        let focused := if kind == "address" then s.focused else s.findFocused
        { depth := 1, id := base + 1 + i, role := "textbox", name := label, focusable := true, box,
          props := [("value", if kind == "address" then s.address else s.find)] ++
            (if focused then [("focused", "true")] else []) }
      else if kind == "tab" then
        { depth := 1, id := base + 1 + i, role := "tab", name := label, focusable := true, box,
          props := [("selected", if b.name == s!"tab:{s.active}" then "true" else "false")] }
      else
        { depth := 1, id := base + 1 + i, role := "button", name := label, focusable := pressable s b.name, box,
          props := if pressable s b.name then [] else [("disabled", "true")] }

/-! ### The pointer -/

/-- The system pointer the window shows (issue 1268). -/
inductive Pointer where
  | arrow
  | hand
  | text
  deriving Repr, BEq

def Pointer.name : Pointer → String
  | .arrow => "arrow"
  | .hand => "hand"
  | .text => "text"

/-- The pointer over `control`, the answer of `hit`: the I-beam over the address bar,
the pointing hand over a control that acts on a click, else the arrow. A back or
forward button with no entry does nothing, so it gets the arrow. `none` is the page:
`onPage` says that a click there acts (a link, a graph node). -/
def pointer (s : Shell) (control : Option String) (onPage : Bool) : Pointer :=
  match control with
  | none => if onPage then .hand else .arrow
  | some "address" => .text
  | some "find" => .text
  | some "chrome" => .arrow
  | some "back" => if s.canBack then .hand else .arrow
  | some "forward" => if s.canForward then .hand else .arrow
  | some _ => .hand

/-! ### Drawing -/

private def paint (c : Rendering.Color) (x y w h : Nat) : Rendering.Node :=
  .paint {primitive := {geometry := .rect (Float.ofNat x) (Float.ofNat y) (Float.ofNat w) (Float.ofNat h),style := {fill := .solid c}}}

private def scrollThumbLength (view content scale : Nat) : Nat :=
  min view (max (18 * scale) (view * view / content))

private def scrollThumbOffset (view length limit position : Nat) : Nat :=
  let travel := view - length
  min travel (position * travel / limit)

/-- Kind: bounds. The entire indicator stays inside the page viewport. -/
private theorem scrollThumb_fits (view content scale limit position : Nat) :
    scrollThumbOffset view (scrollThumbLength view content scale) limit position +
      scrollThumbLength view content scale ≤ view := by
  have lengthBound : scrollThumbLength view content scale ≤ view := Nat.min_le_left _ _
  have offsetBound : scrollThumbOffset view (scrollThumbLength view content scale) limit position ≤
      view - scrollThumbLength view content scale := Nat.min_le_left _ _
  omega

/-- A read-only scroll-position indicator, in page coordinates, for native desktop frames.
Its outline keeps the thumb visible against both light and dark page content. -/
def scrollIndicator (s : Shell) (width view content : Nat) : List Rendering.Node :=
  let u := unit s
  if content ≤ view || view < 18 * u || width < 10 * u then [] else
    let rows := scrollThumbLength view content u
    let y := s.scroll + scrollThumbOffset view rows (content - view) s.scroll
    [paint (hex 248 249 251) (width - 7 * u) y (5 * u) rows,
     paint (hex 59 66 77) (width - 6 * u) (y + u) (3 * u) (rows - 2 * u)]

/-- The thumb of `scrollIndicator` for a host that draws it as a raster of its own (the scroll
composite of `WebDocument`, record section 14 of the layers record): its offset from the top of
the view and its rows; `none` when `scrollIndicator` draws nothing. -/
def scrollThumb (s : Shell) (width view content : Nat) : Option (Nat × Nat) :=
  let u := unit s
  if content ≤ view || view < 18 * u || width < 10 * u then none else
    let rows := scrollThumbLength view content u
    some (scrollThumbOffset view rows (content - view) s.scroll, rows)

/-- The thumb of `scrollIndicator` with its left edge at x 0 and its top at row 0: 5 units wide.
`scrollIndicator` draws these nodes moved by `width - 7 * unit s` and by `s.scroll` plus the
offset of `scrollThumb` (`scrollIndicator_thumb`). -/
def scrollThumbNodes (s : Shell) (rows : Nat) : List Rendering.Node :=
  let u := unit s
  [paint (hex 248 249 251) 0 0 (5 * u) rows, paint (hex 59 66 77) u u (3 * u) (rows - 2 * u)]

/-- The column of the left edge of the thumb, and its width (`scrollThumbNodes`). -/
def scrollThumbLeft (s : Shell) (width : Nat) : Nat := width - 7 * unit s
def scrollThumbWidth (s : Shell) : Nat := 5 * unit s

/-- Kind: equality. Says: `scrollIndicator` is empty exactly when `scrollThumb` is `none`, and
otherwise is the two rectangles of `scrollThumbNodes` placed at column `width - 7 * unit s` and
row `s.scroll` plus the thumb offset. Does not say: that a translated raster of
`scrollThumbNodes` has the same pixels (checked by the picture compare). -/
theorem scrollIndicator_thumb (s : Shell) (width view content : Nat) :
    scrollIndicator s width view content = match scrollThumb s width view content with
      | none => []
      | some (offset, rows) =>
        [paint (hex 248 249 251) (width - 7 * unit s) (s.scroll + offset) (5 * unit s) rows,
         paint (hex 59 66 77) (width - 6 * unit s) (s.scroll + offset + unit s) (3 * unit s) (rows - 2 * unit s)] := by
  simp only [scrollIndicator, scrollThumb]
  split <;> rfl

#print axioms scrollIndicator_thumb

/-- NeXT bevel: light on the top and left, dark on the bottom and right. -/
private def bevel (s : Shell) (t : Theme) (face : Rendering.Color) (raised : Bool) (x y w h : Nat) : List Rendering.Node :=
  let u := unit s
  let (a,b) := if raised then (t.light,t.dark) else (t.dark,t.light)
  [paint face x y w h,paint a x y w u,paint a x y u h,paint b x (y+h-u) w u,paint b (x+w-u) y u h]

/-- Rows of a bitmap as runs, one rectangle for each run. -/
private def bitmapNodes (c : Rendering.Color) (rows : List Nat) (columns x y size : Nat) : List Rendering.Node := Id.run do
  let mut out : List Rendering.Node := []
  for (bits,row) in rows.zipIdx do
    let mut start : Option Nat := none
    for col in [:columns+1] do
      let on := col < columns && bits / (2^(columns-1-col)) % 2 == 1
      match start,on with
      | none,true => start := some col
      | some first,false =>
        out := paint c (x+first*size) (y+row*size) ((col-first)*size) size :: out
        start := none
      | _,_ => pure ()
  return out

private def glyphRows (c : Char) : List Nat :=
  let r := NativeFont.bitmap c
  [r.row0,r.row1,r.row2,r.row3,r.row4,r.row5,r.row6]

private def text (c : Rendering.Color) (value : String) (x y size : Nat) : List Rendering.Node :=
  value.toList.zipIdx.flatMap fun (ch,i) =>
    if ch == ' ' then [] else bitmapNodes c (glyphRows ch) 5 (x+i*6*size) y size

/-- Glyph outlines for printable ASCII, indexed from U+0020. Prepared once
when the host supplies its bundled monospace face. -/
structure AddressFont where
  advance : Nat := 1
  glyphs : Array (Option (List Rendering.Geometry)) := #[]
  /-- The address text shaped with the held faces (the monospace face first, then the page
  font list with its fallback faces, emoji included), when the text has a character that
  the outlines above do not draw (`AddressFont.needsShaping`). The engine shapes it once for
  each text and font list (`WebDocument.chromeAddressFont`); the chrome only reads it. -/
  shaped : Option (String × Rendering.FontProvider.Word) := none

private def addressText (font : AddressFont) (c : Rendering.Color)
    (value : String) (x y size : Nat) : List Rendering.Node :=
  if font.glyphs.isEmpty then text c value x y size else
  let scale := Float.ofNat (6*size) / Float.ofNat (max 1 font.advance)
  let baseline := Float.ofNat (y+7*size)
  value.toList.zipIdx.flatMap fun (ch,i) =>
    if ch == ' ' then [] else
    let left := x+i*6*size
    let paths := if ch.toNat < 32 then none else font.glyphs[ch.toNat-32]?.join
    match paths with
    | none => bitmapNodes c (glyphRows ch) 5 left y size
    | some shapes =>
      [.group none ⟨scale,0,0,scale,Float.ofNat left,baseline⟩
        (shapes.map fun geometry => .paint {primitive := {geometry, style := {fill := .solid c}}})]

/-- With no held face, address text is drawn by the existing bitmap path. -/
theorem addressText_empty (c : Rendering.Color) (value : String) (x y size : Nat) :
    addressText {} c value x y size = text c value x y size := rfl

#print axioms addressText_empty

private def charWidth (s : Shell) : Nat := 6*dot s
private def fit (s : Shell) (value : String) (room : Nat) : String :=
  let limit := room/charWidth s
  if value.length <= limit then value
  else (String.ofList (value.toList.take (limit-min limit 2))) ++ ".."
/-- The end of a long address is the part that tells pages apart. -/
private def fitEnd (s : Shell) (value : String) (room : Nat) : String :=
  let limit := room/charWidth s
  if value.length <= limit then value
  else ".." ++ String.ofList (value.toList.drop (value.length-(limit-min limit 2)))

/-! ### Shaped address text (issue 1473)

An address with a character outside printable ASCII (an emoji, a letter of another script)
is drawn from the word that the engine shaped with its font list and fallback faces, as page
text is (`Layout.colourNode` for a colour glyph, the outline for the others). Its caret,
selection, cut of a long address and hit test use the shaped advances. A printable ASCII
address keeps the monospace cells of 6 lettering pixels; with no face held, every address
keeps the bitmap path (`addressText_empty`). -/

/-- The text needs the shaped path: it has a character outside printable ASCII, or one that
the monospace outlines do not have. -/
def AddressFont.needsShaping (font : AddressFont) (text : String) : Bool :=
  text.any fun c => c.toNat < 32 || c.toNat > 126 ||
    (!font.glyphs.isEmpty && (font.glyphs[c.toNat-32]?).join.isNone)

/-- The shaped word of `text`, when `text` needs it and the engine gave it. -/
def AddressFont.wordFor (font : AddressFont) (text : String) : Option Rendering.FontProvider.Word :=
  if !font.needsShaping text then none else
  match font.shaped with
  | some (t,w) => if t == text && !w.glyphs.isEmpty then some w else none
  | none => none

/-- Pixels for one font unit of the word at lettering size `size`: the monospace cell
(`advance` units) is 6 lettering pixels wide, as in the outline and bitmap paths; with no
monospace face the em is 10 lettering pixels. -/
def AddressFont.scaleOf (font : AddressFont) (word : Rendering.FontProvider.Word) (size : Nat) : Float :=
  if font.glyphs.isEmpty then Float.ofNat (10*size)/(if word.unitsPerEm > 0 then word.unitsPerEm else 1000)
  else Float.ofNat (6*size)/Float.ofNat (max 1 font.advance)

/-- The left edge, in pixels from the start of the word, of each character `0 .. n` of a
word of `n` characters, and whether a cluster starts there (a place for the caret and for a
cut). A character inside a cluster (a ZWJ sequence, a mark) has the edge of its cluster's
start; `n` has the word's advance. -/
def caretEdges (word : Rendering.FontProvider.Word) (n : Nat) (scale : Float) : Array Float × Array Bool := Id.run do
  let mut starts : Array (Option Float) := Array.replicate (n+1) none
  for g in word.glyphs do
    if g.clusterStart < n then
      let x := g.x*scale
      starts := starts.modify g.clusterStart fun o => some (match o with | some v => min v x | none => x)
  let mut edges : Array Float := #[]
  let mut stops : Array Bool := #[]
  let mut last : Float := 0
  for i in [:n+1] do
    let e := if i == n then some (word.advance*scale) else starts[i]!
    match e with
    | some x => last := x; edges := edges.push x; stops := stops.push true
    | none => edges := edges.push last; stops := stops.push (i == 0)
  return (edges,stops)

/-- The address as shaped text in its field: characters `first ..< last` are shown, `lead`
pixels after the text's start (the width of a ".." mark when the start is cut), with a ".."
mark after them when `last` is before the end. -/
structure AddressView where
  word : Rendering.FontProvider.Word
  scale : Float
  edges : Array Float
  stops : Array Bool
  first : Nat
  last : Nat
  lead : Nat

private def pixel (x : Float) : Nat := if x > 0 then x.round.toUInt64.toNat else 0

/-- The view of `text` in `room` pixels at lettering size `size`. `cutEnd`: a long text keeps
its start (the page loads); otherwise it keeps its end, which tells pages apart. The cuts are
at cluster starts, so no emoji sequence is drawn in part. -/
def addressView (font : AddressFont) (text : String) (room size : Nat) (cutEnd : Bool) : Option AddressView := do
  let word ← font.wordFor text
  let n := text.length
  let scale := font.scaleOf word size
  let (edges,stops) := caretEdges word n scale
  let total := edges[n]!
  let base : AddressView := ⟨word,scale,edges,stops,0,n,0⟩
  if total <= Float.ofNat room then return base
  let mark := 12*size
  let fits := Float.ofNat (room-min room mark)
  if cutEnd then
    -- The last cluster start whose text from 0 fits.
    let last := (List.range (n+1)).foldl (fun best i => if stops[i]! && edges[i]! <= fits then i else best) 0
    return {base with last}
  else
    -- The first cluster start whose text to the end fits.
    let first := (List.range (n+1)).reverse.foldl (fun best i => if stops[i]! && total-edges[i]! <= fits then i else best) n
    return {base with first,lead := mark}

/-- The x of the caret before character `i`, from the field's text start `textX`. -/
def AddressView.caretX (v : AddressView) (textX i : Nat) : Nat :=
  let i := min v.last (max v.first i)
  textX+v.lead+pixel (v.edges[i]!-v.edges[v.first]!)

/-- The glyphs of the characters `a ..< b` (of those shown) in colour `c`, on the baseline of
the bitmap rows (`y+7*size`). -/
def AddressView.glyphNodes (v : AddressView) (c : Rendering.Color) (textX y size a b : Nat) : List Rendering.Node :=
  let a := max a v.first
  let b := min b v.last
  let left := Float.ofNat (textX+v.lead)-v.edges[v.first]!
  let top := Float.ofNat (y+7*size)-v.word.ascent*v.scale
  v.word.glyphs.toList.flatMap fun g =>
    if g.clusterStart < a || g.clusterStart >= b then [] else
    let x := left+g.x*v.scale
    let gy := top+g.y*v.scale
    match Rendering.Layout.colourNode 0 g x gy v.scale c with
    | some (.paint item) => [.paint {item with source := none}]
    | some other => [other]
    | none => g.geometry.map fun geometry =>
      .paint {primitive := {geometry, style := {fill := .solid c}, transform := ⟨v.scale,0,0,v.scale,x,gy⟩}}

/-- The ".." marks of a cut view, drawn as other address text. -/
def AddressView.marks (v : AddressView) (font : AddressFont) (c : Rendering.Color) (textX y size : Nat) : List Rendering.Node :=
  (if v.first > 0 then addressText font c ".." textX y size else []) ++
  (if v.last < v.edges.size-1 then addressText font c ".." (v.caretX textX v.last) y size else [])

/-- The character index nearest to the press at `x`: the cluster start among those shown
whose caret is closest. -/
def AddressView.indexAt (v : AddressView) (textX x : Nat) : Nat :=
  (List.range (v.last+1-v.first)).foldl (fun best k =>
    let i := v.first+k
    if !v.stops[i]! then best else
    let d := fun j => let cx := v.caretX textX j; if cx > x then cx-x else x-cx
    if d i < d best then i else best) v.first

theorem AddressFont.wordFor_empty (text : String) : AddressFont.wordFor {} text = none := by
  unfold AddressFont.wordFor; split <;> rfl

/-- Kind: equality. Says: with no face held (`{}`), no address has a shaped view, so the field
draws every address with the cell path of `addressText_empty`. Does not say: what is drawn
when a face is held. -/
theorem addressView_empty (text : String) (room size : Nat) (cutEnd : Bool) :
    addressView {} text room size cutEnd = none := by
  simp [addressView, AddressFont.wordFor_empty]

#print axioms addressView_empty

-- A word of three characters: `a` (600 units), an emoji of 1000 units, `b` (600 units); a
-- monospace cell of 600 units, so at lettering size 2 a cell is 12 px and the emoji 20 px.
private def wideText : String := String.ofList ['a',Char.ofNat 0x1F995,'b']
private def wideWord : Rendering.FontProvider.Word :=
  ⟨wideText,"",0,"","",16,1000,800,200,0,
   #[⟨1,0,0,600,0,1,[],none⟩,⟨2,600,0,1000,1,2,[.rect 0 0 10 10],none⟩,⟨3,1600,0,600,2,3,[],none⟩],2200⟩
private def wideFont : AddressFont :=
  {advance := 600, glyphs := Array.replicate 95 (some []), shaped := some (wideText,wideWord)}
#guard wideFont.needsShaping wideText && !wideFont.needsShaping "https://example.org/a"
-- Printable ASCII keeps the cells even when a shaped word is given.
#guard (addressView wideFont "ab" 1000 2 false).isNone
-- The caret after the emoji is 20 px after the caret before it; the cells around are 12 px.
#guard (addressView wideFont wideText 1000 2 false).map (fun v => (List.range 4).map (v.caretX 0)) == some [0,12,32,44]
-- A press goes to the nearest caret place.
#guard (addressView wideFont wideText 1000 2 false).map (fun v => [v.indexAt 0 20,v.indexAt 0 25,v.indexAt 0 100]) == some [1,2,3]
-- 40 px of room: the start is cut at a cluster start, after a ".." mark of 24 px.
#guard (addressView wideFont wideText 40 2 false).map (fun v => (v.first,v.lead,v.caretX 0 2,v.caretX 0 3)) == some (2,24,24,36)
-- The page loads: the end is cut instead.
#guard (addressView wideFont wideText 40 2 true).map (fun v => (v.first,v.last)) == some (0,1)
-- The emoji glyph is drawn from its outline, scaled by 0.02, at 12 px.
#guard ((addressView wideFont wideText 1000 2 false).map fun v => (v.glyphNodes (hex 0 0 0) 0 0 2 0 3).length) == some 1

/-- 7 by 7 icons. -/
private def icon : String → List Nat
  | "back" => [0b0001000,0b0011000,0b0111111,0b1111111,0b0111111,0b0011000,0b0001000]
  | "forward" => [0b0001000,0b0001100,0b1111110,0b1111111,0b1111110,0b0001100,0b0001000]
  | "reload" => [0b0111101,0b1000011,0b1000111,0b1000000,0b1000001,0b1000001,0b0111110]
  | "stop" => [0b1000001,0b0100010,0b0010100,0b0001000,0b0010100,0b0100010,0b1000001]
  | "home" => [0b0001000,0b0011100,0b0111110,0b1111111,0b0100010,0b0101010,0b0101010]
  | "source" => [0b0000100,0b0100100,0b0101000,0b1001001,0b0101010,0b0110010,0b0010000]
  | "console" => [0,0b0100000,0b0010000,0b0001000,0b0010000,0b0100111,0]
  | "settings" => [0b0010100,0b1011101,0b0100010,0b1101011,0b0100010,0b1011101,0b0010100]
  | "newTab" => [0b0001000,0b0001000,0b0001000,0b1111111,0b0001000,0b0001000,0b0001000]
  | "close" => [0,0b0100010,0b0010100,0b0001000,0b0010100,0b0100010,0]
  | "star" => [0b0001000,0b0010100,0b1110111,0b1000001,0b0100010,0b0101010,0b0110110]
  | "starFilled" => [0b0001000,0b0011100,0b1111111,0b1111111,0b0111110,0b0111110,0b0110110]
  | "coin" => [0b0011100,0b0100010,0b1011001,0b1011001,0b1011001,0b0100010,0b0011100]
  | _ => []

private def iconAt (s : Shell) (c : Rendering.Color) (name : String) (box : Box) : List Rendering.Node :=
  let size := dot s
  bitmapNodes c (icon name) 7 (box.x+(box.w-7*size)/2) (box.y+(box.h-7*size)/2) size

/-- The paint id of the bitmap of tab `index`: page images use small ids. -/
private def iconPaintId (index : Nat) : Nat := 1048576+index

/-- A tab icon in a square of `side` backing pixels at `x`, `y`: an SVG icon drawn by the
SVG engine at that size, a bitmap scaled to fit it. An icon that does not draw is left out. -/
def iconNodes (icon : TabIcon) (index x y side : Nat) : List Rendering.Node :=
  let at_ : Rendering.Transform := ⟨1,0,0,1,Float.ofNat x,Float.ofNat y⟩
  let clip : Rendering.ClipRect := ⟨0,0,Float.ofNat side,Float.ofNat side,Rendering.identity⟩
  if icon.kind == "svg" then
    match NativeSVG.parse icon.data side side with
    | .ok scene =>
      let m := scene.mapping
      let fit : Rendering.Transform := ⟨m.sx,0,0,m.sy,m.tx-m.minX*m.sx,m.ty-m.minY*m.sy⟩
      [.group none at_ [.clipped none fit clip (WebRenderSVG.fromScene scene).tree]]
    | .error _ => []
  else match NativeImage.base64 icon.data.toUTF8 0 with
    | .ok rgba =>
      if icon.width == 0 || icon.height == 0 || rgba.size != icon.width*icon.height*4 then [] else
      let large := Float.ofNat (max icon.width icon.height)
      let w := Float.ofNat side*Float.ofNat icon.width/large
      let h := Float.ofNat side*Float.ofNat icon.height/large
      let left := (Float.ofNat side-w)/2
      let top := (Float.ofNat side-h)/2
      let map : Rendering.Transform := ⟨Float.ofNat icon.width/w,0,0,Float.ofNat icon.height/h,0,0⟩
      let bitmap : Rendering.Bitmap := {width := icon.width,height := icon.height,rgba}
      [.group none ⟨1,0,0,1,Float.ofNat x+left,Float.ofNat y+top⟩
        [.paint ⟨none,{geometry := .rect 0 0 w h,style := {fill := .image {map,id := iconPaintId index,bitmap}}}⟩]]
    | .error _ => []

private def tabNodes (s : Shell) (t : Theme) (width : Nat) (box : Box) (index : Nat) : List Rendering.Node :=
  let u := unit s
  let active := index == s.active
  let face := if active then t.base else t.back
  let title := ((s.tabs[index]?).map (·.title)).getD ""
  -- The icon, 16 points square, before the title (HTML §4.6.7.8).
  let icon := (s.tabs[index]?).bind (·.icon)
  let iconSide := 16*u
  let shift := if icon.isSome then iconSide+4*u else 0
  let iconPaint := match icon with
    | some i => iconNodes i index (box.x+7*u) (box.y+(box.h-min box.h iconSide)/2+u) iconSide
    | none => []
  -- Arcade capitals: the bitmap font is at its best here.
  let title := (if title.isEmpty then "new tab" else title).toUpper
  let room := box.w-(if s.tabs.size > 1 then 32*u else 14*u)-min (box.w/2) shift
  let colour := if active then t.ink else t.muted
  let mark := if active then [paint t.accent (box.x+u) (box.y+u) (box.w-2*u) (2*u)] else []
  let _ := width
  bevel s t face true box.x box.y box.w (box.h+(if active then u else 0)) ++ mark ++ iconPaint ++
    text colour (fit s title room) (box.x+7*u+shift) (box.y+(box.h-7*dot s)/2+u) (dot s)

private def addressStatusWidth (s : Shell) (box : Box) : Nat :=
  if s.loadFailed && !s.focused && box.w >= 180*unit s then 78*unit s else 0

private def addressStatus (s : Shell) (t : Theme) (box : Box) : List Rendering.Node :=
  let width := addressStatusWidth s box
  if width == 0 then [] else
    let size := smallDot s
    text t.muted "Load failed" (box.x+box.w-width) (box.y+(box.h-7*size)/2) size

private def shownAddress (s : Shell) (room : Nat) : String :=
  if (s.loading || s.loadFailed) && !s.focused then fit s s.address room else fitEnd s s.address room

/-- The body, the selection mark and the caret (as a function of its width, top and height)
of an address drawn from its shaped word (`addressView`), or none when the address keeps
the monospace cells. The colours are those of the cell path. -/
private def shapedAddress (font : AddressFont) (s : Shell) (t : Theme) (textX textY room size : Nat) :
    Option (List Rendering.Node × List Rendering.Node × (Nat → Nat → Nat → List Rendering.Node)) := do
  let v ← addressView font s.address room size ((s.loading || s.loadFailed) && !s.focused)
  let u := unit s
  let clampI := fun (i : Nat) => min v.last (max v.first i)
  let lo := clampI (min s.anchor s.cursor)
  let hi := clampI (max s.anchor s.cursor)
  let n := s.address.length
  let selecting := s.focused && hi > lo
  let glyphs := fun (c : Rendering.Color) (a b : Nat) => v.glyphNodes c textX textY size a b
  let body := (if selecting then glyphs t.wellInk 0 lo ++ glyphs t.selectedInk lo hi ++ glyphs t.wellInk hi n
    else glyphs t.wellInk 0 n) ++ v.marks font t.wellInk textX textY size
  let marked := if selecting
    then [paint t.selected (v.caretX textX lo-u) (textY-u) (v.caretX textX hi-v.caretX textX lo) (7*size+2*u)] else []
  let cursor := fun (w top h : Nat) =>
    if s.focused && hi == lo then [paint t.accent (v.caretX textX s.cursor) top w h] else []
  return (body,marked,cursor)

private def addressNodes (font : AddressFont) (s : Shell) (t : Theme) (box : Box) : List Rendering.Node :=
  let u := unit s
  let size := dot s
  let textX := box.x+22*u
  let textY := box.y+(box.h-7*size)/2
  let room := box.w-28*u-addressStatusWidth s box
  let prompt := text t.accent ">" (box.x+8*u) textY size
  let shown := shownAddress s room
  -- The column of address position `i` in the shown text: the start of a long
  -- address is cut off, so the columns count from its end.
  let column := fun (i : Nat) => min shown.length (i+shown.length-s.address.length)
  let lo := column (min s.anchor s.cursor)
  let hi := column (max s.anchor s.cursor)
  let selecting := s.focused && hi > lo
  -- Selected text has its own colour on the selection colour; the text before and after it
  -- keeps the well's ink. Every letter stays in its column.
  let piece := fun (c : Rendering.Color) (a b : Nat) =>
    text c (String.ofList ((shown.toList.drop a).take (b-a))) (textX+a*charWidth s) textY size
  let body := if s.address.isEmpty && !s.focused
    then text t.dark (fit s "url, search or :command" room) textX textY size
    else if selecting then piece t.wellInk 0 lo ++ piece t.selectedInk lo hi ++ piece t.wellInk hi shown.length
    else text t.wellInk shown textX textY size
  let marked := if selecting
    then [paint t.selected (textX+lo*charWidth s-u) (textY-u) ((hi-lo)*charWidth s) (7*size+2*u)] else []
  -- As in a macOS text field, a selection hides the caret.
  let cursor := if s.focused && hi == lo then [paint t.accent (textX+column s.cursor*charWidth s) (textY-u) (5*size) (7*size+2*u)] else []
  let (body,marked,cursor) := match shapedAddress font s t textX textY room size with
    | some (b,m,c) => (b,m,c (5*size) (textY-u) (7*size+2*u))
    | none => (body,marked,cursor)
  bevel s t t.well false box.x box.y box.w box.h ++ prompt ++ marked ++ cursor ++ body ++ addressStatus s t box

/-- What the find field shows after the text: the current match and the count, or none. -/
def findLabel (s : Shell) : String :=
  if s.find.isEmpty then "" else if s.findCount == 0 then "none" else s!"{s.findCurrent}/{s.findCount}"

/-- The find field (Command-F): a well like the address bar, with the text looked for, a caret
when it has the focus, and the current match and the count at its right. -/
private def findNodes (s : Shell) (t : Theme) (box : Box) : List Rendering.Node :=
  let u := unit s
  let size := dot s
  let textX := box.x+22*u
  let textY := box.y+(box.h-7*size)/2
  let label := findLabel s
  let labelW := label.length*charWidth s
  let room := box.w-min box.w (30*u+labelW)
  let shown := fitEnd s s.find room
  let body := if s.find.isEmpty && !s.findFocused then text t.dark (fit s "find" room) textX textY size
    else text t.wellInk shown textX textY size
  let cursor := if s.findFocused then [paint t.accent (textX+shown.length*charWidth s) (textY-u) (5*size) (7*size+2*u)] else []
  bevel s t t.well false box.x box.y box.w box.h ++ text t.accent "?" (box.x+8*u) textY size ++ body ++ cursor ++
    text t.dark label (box.x+box.w-min (box.x+box.w) (8*u+labelW)) textY size

/-! ### The flat look

Flat faces, a rounded address field with a focus ring, and line icons as vector strokes on a
16-unit grid. The boxes, and so every hit test, press box and height, are the classic ones
(`boxes`): only the paint differs. -/

private def fl (n : Nat) : Float := Float.ofNat n

/-- 16 points of the unit circle, from angle 0 (right) clockwise on screen. Circles of the
chrome are these polygons: the chrome is drawn again on each change of the fold, and a
16-sided polygon costs the engine far less than a curve to flatten. -/
private def unitCircle : List (Float × Float) :=
  (List.range 16).map fun i => let a := Float.ofNat i*0.39269908169872414; (Float.cos a,Float.sin a)

/-- A filled circle, as a 16-sided polygon. -/
private def disk (c : Rendering.Color) (cx cy r : Float) : Rendering.Node :=
  .paint {primitive := {geometry := .polygon (unitCircle.map fun (x,y) => ⟨cx+r*x,cy+r*y⟩),style := {fill := .solid c}}}

/-- A filled rectangle with corners of radius `r` (at most half the shorter side): two
rectangles and four circles. Opaque colours only, as the overlaps paint twice. -/
private def rounded (c : Rendering.Color) (x y w h r : Nat) : List Rendering.Node :=
  let r := min r (min w h/2)
  if r == 0 then [paint c x y w h] else
  -- A pill (the corners meet): one rectangle and the two end circles.
  if 2*r ≥ h then [paint c (x+r) y (w-2*r) h,disk c (fl (x+r)) (fl y+fl h/2) (fl h/2),disk c (fl (x+w-r)) (fl y+fl h/2) (fl h/2)] else
  [paint c (x+r) y (w-2*r) h,paint c x (y+r) w (h-2*r),
   disk c (fl (x+r)) (fl (y+r)) (fl r),disk c (fl (x+w-r)) (fl (y+r)) (fl r),
   disk c (fl (x+r)) (fl (y+h-r)) (fl r),disk c (fl (x+w-r)) (fl (y+h-r)) (fl r)]

/-- A stroke with square caps and mitred joins: no round piece for the engine to flatten. -/
private def strokeStyle (c : Rendering.Color) (w : Float) : Rendering.Style :=
  {fill := .none,stroke := .solid c,strokeWidth := w,lineCap := .square,lineJoin := .miter}

/-- An open line through `points`. -/
private def polyline (c : Rendering.Color) (w : Float) : List (Float × Float) → List Rendering.Node
  | [] => []
  | (x,y)::rest =>
    [.paint {primitive := {geometry := .path [.path ⟨x,y⟩ (rest.map fun (a,b) => .line ⟨a,b⟩) false],style := strokeStyle c w}}]

/-- One line icon on the 16-unit grid, as strokes in grid units: polylines, rings (centre and
radius, a closed 16-sided line) and arcs (centre, radius and the `unitCircle` points, in order). -/
private inductive Stroke where
  | line (points : List (Float × Float))
  | ring (cx cy r : Float)
  | arc (cx cy r : Float) (points : List Nat)
  /-- A filled shape: closed outlines, filled even-odd (an outline inside another is a hole). -/
  | solid (outlines : List (List (Float × Float)))

/-- The gear: one filled shape, eight teeth round a ring (the 16 points of `unitCircle`
alternate between radius 7 and 5.2, each two points wide so a tooth has a flat top), with
the hub as a hole. -/
private def gear : List Stroke :=
  let teeth := (List.range 16).flatMap fun i =>
    match unitCircle[i]? with
    | some (x,y) =>
      let r := if i % 2 == 0 then 7 else 5.2
      [(8+r*(x*0.98+y*0.2),8+r*(y*0.98-x*0.2)),(8+r*(x*0.98-y*0.2),8+r*(y*0.98+x*0.2))]
    | none => []
  [.solid [teeth,unitCircle.map fun (x,y) => (8+2.3*x,8+2.3*y)]]

/-- The five-pointed star of the bookmark control on the 16-unit grid: outer radius 6.6, inner
radius 2.7, centre (8, 8.5), first point up. -/
private def starPoints : List (Float × Float) :=
  let outer := [(8.0,1.9),(14.28,6.46),(11.88,13.84),(4.12,13.84),(1.72,6.46)]
  let inner := [(9.59,6.31),(10.57,9.33),(8.0,11.2),(5.43,9.33),(6.41,6.31)]
  (outer.zip inner).flatMap fun (o,i) => [o,i]

private def lineIcon : String → List Stroke
  | "back" => [.line [(3.5,8),(12.5,8)],.line [(7.5,4),(3.5,8),(7.5,12)]]
  | "forward" => [.line [(3.5,8),(12.5,8)],.line [(8.5,4),(12.5,8),(8.5,12)]]
  -- Three quarters of a circle from the upper right, back over the top, with the arrow at its start.
  | "reload" => [.arc 8 8 4.8 [14,13,12,11,10,9,8,7,6,5,4,3,2],.line [(11.4,1.6),(11.4,4.6),(14.4,4.6)]]
  | "stop" => [.line [(4.5,4.5),(11.5,11.5)],.line [(11.5,4.5),(4.5,11.5)]]
  | "home" => [.line [(2.5,8),(8,3),(13.5,8)],.line [(4.5,6.5),(4.5,13),(11.5,13),(11.5,6.5)],.line [(7,13),(7,9.5),(9,9.5),(9,13)]]
  | "settings" => gear
  | "source" => [.line [(5.5,4.5),(2,8),(5.5,11.5)],.line [(10.5,4.5),(14,8),(10.5,11.5)],.line [(9,3.5),(7,12.5)]]
  | "console" => [.line [(3,4),(7,8),(3,12)],.line [(9,12),(13,12)]]
  | "newTab" => [.line [(8,3.5),(8,12.5)],.line [(3.5,8),(12.5,8)]]
  | "close" => [.line [(5,5),(11,11)],.line [(11,5),(5,11)]]
  | "search" => [.ring 7 7 4,.line [(10,10),(13.5,13.5)]]
  | "tabs" => [.line [(3,3),(13,3),(13,13),(3,13),(3,3)]]
  | "star" => [.line (starPoints ++ starPoints.take 1)]
  | "starFilled" => [.solid [starPoints]]
  | _ => []

/-- Icon `name` in colour `c`, `side` backing pixels square, centred in `box`; the strokes are
`weight` grid units wide. -/
private def lineIconAt (c : Rendering.Color) (name : String) (box : Box) (side : Nat) (weight : Float := 1.8) :
    List Rendering.Node :=
  let k := fl side/16
  let x0 := fl box.x+(fl box.w-fl side)/2
  let y0 := fl box.y+(fl box.h-fl side)/2
  let p := fun (x y : Float) => (x0+x*k,y0+y*k)
  let w := weight*k
  let around := fun (cx cy r : Float) (q : Float × Float) => p (cx+r*q.1) (cy+r*q.2)
  let contour := fun (closed : Bool) (pts : List (Float × Float)) => match pts with
    | [] => Rendering.Contour.empty closed
    | (sx,sy)::rest => Rendering.Contour.path ⟨sx,sy⟩ (rest.map fun (a,b) => .line ⟨a,b⟩) closed
  -- A line is not stroked (stroking is the costly part of the chrome): each segment is a filled
  -- quadrilateral `w` wide, lengthened by half of `w` at both ends so joins have no gaps. Every
  -- quadrilateral winds the same way, so with the nonzero rule their overlaps stay filled.
  let h := w/2
  let quad := fun (a b : Float × Float) =>
    let dx := b.1-a.1
    let dy := b.2-a.2
    let len := Float.sqrt (dx*dx+dy*dy)
    if len == 0 then [] else
    let ux := dx/len*h
    let uy := dy/len*h
    let (ax,ay) := (a.1-ux,a.2-uy)
    let (bx,by_) := (b.1+ux,b.2+uy)
    [contour true [(ax-uy,ay+ux),(bx-uy,by_+ux),(bx+uy,by_-ux),(ax+uy,ay-ux)]]
  let segments := fun (closed : Bool) (pts : List (Float × Float)) =>
    let next := pts.drop 1 ++ (if closed then pts.take 1 else [])
    (pts.zip next).flatMap fun (a,b) => quad a b
  -- One filled path for an icon's lines and one for its solid shapes: at most two primitives.
  let lines := (lineIcon name).flatMap fun
    | .line points => segments false (points.map fun (x,y) => p x y)
    | .ring cx cy r => segments true (unitCircle.map (around cx cy r))
    | .arc cx cy r points => segments false (points.filterMap fun i => (unitCircle[i]?).map (around cx cy r))
    | .solid _ => []
  let fills := (lineIcon name).flatMap fun
    | .solid outlines => outlines.map fun o => contour true (o.map fun (x,y) => p x y)
    | _ => []
  (if lines.isEmpty then [] else [.paint {primitive := {geometry := .path lines,style := {fill := .solid c,rule := .nonzero}}}]) ++
  (if fills.isEmpty then [] else [.paint {primitive := {geometry := .path fills,style := {fill := .solid c,rule := .evenodd}}}])

/-- A tab of the flat look: the active one a raised card in the toolbar's face, joined to it;
the others plain, with a hairline between them. -/
private def flatTab (s : Shell) (t : Theme) (box : Box) (index : Nat) : List Rendering.Node :=
  let u := unit s
  let active := index == s.active
  let title := ((s.tabs[index]?).map (·.title)).getD ""
  let icon := (s.tabs[index]?).bind (·.icon)
  let iconSide := 16*u
  let shift := if icon.isSome then iconSide+6*u else 0
  let iconPaint := match icon with
    | some i => iconNodes i index (box.x+9*u) (box.y+(box.h-min box.h iconSide)/2+u) iconSide
    | none => []
  let title := if title.isEmpty then "New tab" else title
  let room := box.w-(if s.tabs.size > 1 then 34*u else 18*u)-min (box.w/2) shift
  let card := if active then rounded t.base box.x (box.y+u) box.w (box.h+8*u) (8*u) else
    [paint t.dark (box.x+box.w-u) (box.y+6*u) u (box.h-min box.h (10*u))]
  card ++ iconPaint ++
    text (if active then t.ink else t.muted) (fit s title room) (box.x+9*u+shift) (box.y+(box.h-7*dot s)/2+2*u) (dot s)

/-- The address field of the flat look: a pill in the field colour, ringed in the accent while
it has the focus; a search mark, then the text, the selection and a thin caret. The text
columns are those of the classic field (`addressNodes`), so a press lands on the same letter. -/
private def flatAddress (font : AddressFont) (s : Shell) (t : Theme) (box : Box) : List Rendering.Node :=
  let u := unit s
  let size := dot s
  let textX := box.x+22*u
  let textY := box.y+(box.h-7*size)/2
  let room := box.w-28*u-addressStatusWidth s box
  let shown := shownAddress s room
  let column := fun (i : Nat) => min shown.length (i+shown.length-s.address.length)
  let lo := column (min s.anchor s.cursor)
  let hi := column (max s.anchor s.cursor)
  let selecting := s.focused && hi > lo
  let piece := fun (c : Rendering.Color) (a b : Nat) =>
    addressText font c (String.ofList ((shown.toList.drop a).take (b-a))) (textX+a*charWidth s) textY size
  let body := if s.address.isEmpty && !s.focused
    then addressText font t.muted (fit s "Search or type a URL" room) textX textY size
    else if selecting then piece t.wellInk 0 lo ++ piece t.selectedInk lo hi ++ piece t.wellInk hi shown.length
    else addressText font t.wellInk shown textX textY size
  let marked := if selecting
    then [paint t.selected (textX+lo*charWidth s-u) (textY-u) ((hi-lo)*charWidth s) (7*size+2*u)] else []
  let cursor := if s.focused && hi == lo then [paint t.accent (textX+column s.cursor*charWidth s) (textY-2*u) (max 1 (3*u/2)) (7*size+4*u)] else []
  -- Text with a character the monospace cells do not draw: the shaped word (issue 1473).
  let (body,marked,cursor) := match shapedAddress font s t textX textY room size with
    | some (b,m,c) => (b,m,c (max 1 (3*u/2)) (textY-2*u) (7*size+4*u))
    | none => (body,marked,cursor)
  let r := box.h/2
  let field := if s.focused
    then rounded t.accent (box.x-2*u) (box.y-2*u) (box.w+4*u) (box.h+4*u) (r+2*u) ++ rounded t.base box.x box.y box.w box.h r
    else rounded t.well box.x box.y box.w box.h r
  let mark := lineIconAt t.muted "search" {name := "search",x := box.x+5*u,y := box.y,w := 14*u,h := box.h} (12*u) 1.8
  field ++ mark ++ marked ++ cursor ++ body ++ addressStatus s t box

/-- The find field of the flat look: a pill like the address field, with the count at its right. -/
private def flatFind (s : Shell) (t : Theme) (box : Box) : List Rendering.Node :=
  let u := unit s
  let size := dot s
  let textX := box.x+22*u
  let textY := box.y+(box.h-7*size)/2
  let label := findLabel s
  let labelW := label.length*charWidth s
  let room := box.w-min box.w (30*u+labelW)
  let shown := fitEnd s s.find room
  let body := if s.find.isEmpty && !s.findFocused then text t.muted (fit s "Find in page" room) textX textY size
    else text t.wellInk shown textX textY size
  let cursor := if s.findFocused then [paint t.accent (textX+shown.length*charWidth s) (textY-2*u) (max 1 (3*u/2)) (7*size+4*u)] else []
  let r := box.h/2
  let field := if s.findFocused
    then rounded t.accent (box.x-2*u) (box.y-2*u) (box.w+4*u) (box.h+4*u) (r+2*u) ++ rounded t.base box.x box.y box.w box.h r
    else rounded t.well box.x box.y box.w box.h r
  field ++ lineIconAt t.muted "search" {name := "search",x := box.x+5*u,y := box.y,w := 14*u,h := box.h} (12*u) 1.8 ++ body ++ cursor ++
    text t.muted label (box.x+box.w-min (box.x+box.w) (10*u+labelW)) textY size

/-- The controls of the full chrome in a flat theme: the tab strip, the toolbar, round
buttons that show a circle while pressed, and the settings button always in a circle of the
field colour, so it is easy to find. -/
private def flatControlNodes (s : Shell) (t : Theme) (width : Nat) (font : AddressFont) : List Rendering.Node := Id.run do
  let u := unit s
  let row := tabRow s width
  let mut out := [paint t.back 0 0 width row,paint t.base 0 row width (navRow s)]
  let down := fun (name : String) => s.pressed == name && pressable s name
  let circle := fun (c : Rendering.Color) (box : Box) => disk c (fl box.x+fl box.w/2) (fl box.y+fl box.h/2) (fl (min box.w box.h)/2)
  let iconSide := 20*u
  for box in boxes s width do
    match box.name.splitOn ":" with
    | ["tab",i] => out := out ++ flatTab s t box (i.toNat?.getD 0)
    | ["close",_] =>
      out := out ++ (if down box.name then [circle t.light box] else []) ++ lineIconAt t.muted "close" box (12*u) 1.8
    | ["newTab"] => out := out ++ (if down box.name then [circle t.light box] else []) ++ lineIconAt t.ink "newTab" box (14*u)
    | ["address"] => out := out ++ flatAddress font s t box
    | ["find"] => out := out ++ flatFind s t box
    | [name] =>
      if menuItemNames.contains name then
        let size := menuSize s width
        let label := menuLabel box.name
        out := out ++ rounded (if down box.name then t.light else t.well) box.x box.y box.w box.h (box.h/2) ++
          text (if pressable s name then t.ink else t.muted) label (box.x+(box.w-min box.w (label.length*6*size-size))/2) (box.y+(box.h-7*size)/2) size
      else match name with
      | "tabs" =>
        out := out ++ (if down box.name then [circle t.light box] else []) ++ lineIconAt t.ink "tabs" box iconSide ++
          text t.ink (toString s.tabs.size) (box.x+(box.w-5*dot s)/2) (box.y+(box.h-7*dot s)/2) (dot s)
      | "settings" =>
        out := out ++ [circle (if down box.name then t.light else t.well) box] ++ lineIconAt t.ink "settings" box iconSide 1.6
      | _ =>
        let enabled := (name != "back" || s.canBack) && (name != "forward" || s.canForward)
        let shape := starShape s (if name == "reload" && s.loading then "stop" else name)
        out := out ++ (if down box.name then [circle t.light box] else []) ++
          lineIconAt (if enabled then t.ink else t.muted) shape box iconSide
    | _ => pure ()
  if !narrow s width then
    let label := toString s.pages
    let x := width-(label.length*charWidth s)-16*u
    let y := (row-7*dot s)/2+u
    out := out ++ [disk t.coin (fl (x-6*u)) (fl y+fl (7*dot s)/2) (fl (2*u))] ++ text t.coin label x y (dot s)
    if !s.script.isEmpty then
      out := out ++ text t.coin s.script (x-14*u-(s.script.length+1)*charWidth s) y (dot s)
  return out

/-- The load progress in thousandths, as Safari's progress bar along the bottom of its address
bar (owner, 2026-12-07: "It should be more conventional across behaviour of other browsers").
WebKit's `ProgressTracker` starts a load at 0.1 (`initialProgressValue`) and only moves it
forward; this follows it from the host's facts. Before the document's bytes are done the bar
creeps from 100 toward 500 with time; after them, it goes from 500 toward 1000 with the
subresources done and with time, and stays under 1000 until the commit. Both parts only grow
with each fact. -/
def loadPermille (s : Shell) : Nat :=
  if !s.loadKnown then 100
  else if !s.loadDocument then 100 + 400*s.loadMs/(s.loadMs+3000)
  else
    let work := s.loadDone + s.loadMs/500
    500 + 450*work/(work+8)

#guard loadPermille {loading := true} == 100
#guard loadPermille {loadKnown := true} == 100 && loadPermille {loadKnown := true, loadMs := 3000} == 300
#guard loadPermille {loadKnown := true, loadMs := 60000} < 500
#guard loadPermille {loadKnown := true, loadDocument := true} == 500
#guard loadPermille {loadKnown := true, loadDocument := true, loadDone := 8} == 725
#guard loadPermille {loadKnown := true, loadDocument := true, loadDone := 10000} < 1000

/-- The colour of the progress bar. On iOS with Boring mode on, UIKit's `systemBlue`, the tint of
Safari's progress bar (Apple Human Interface Guidelines, Color: systemBlue is RGB 0 122 255 in
the light appearance and 10 132 255 in the dark); elsewhere the theme's accent. -/
private def progressColor (s : Shell) (t : Theme) : Rendering.Color :=
  if s.platform == "ios" && s.boringMode then
    -- dark as `themeOf` decides it
    if s.theme == "dark" || (s.dark && !["light","classic","arcade"].contains s.theme)
    then hex 10 132 255 else hex 0 122 255
  else t.accent

/-- The toolbar edge. While a page loads, a solid bar fills the rail from the left to
`loadPermille`, `edge` high (3 points: 3 backing pixels for each point of `scale`), in
`progressColor` (Safari: a bar along the bottom edge of the address bar, shown at once when the
load starts). -/
private def edgeNodes (s : Shell) (t : Theme) (width : Nat) : List Rendering.Node := Id.run do
  let y := height s width-edge s
  let u := unit s
  let base := if t.flat then
    [paint t.base 0 y width (edge s-u), paint t.dark 0 (y+edge s-u) width u]
  else [paint t.dark 0 y width u, paint t.accent 0 (y+u) width (edge s-u)]
  if s.loadFailed then return [paint (hex 183 55 55) 0 y width u] ++ base.drop 1
  if !s.loading then return base
  let fill := width*loadPermille s/1000
  return [paint t.dark 0 y width (edge s), paint (progressColor s t) 0 y fill (edge s)]

/-- The hint of a back or forward swipe (WebGesture): a dark tile with the back or forward
arrow, which comes in from its edge across the navigation row as the swipe goes on, and an
ink line along the chrome's edge from that side. At 100 the tile is the accent colour:
lifting the finger now goes. A folded chrome (`collapse` above 0) has room only for the line. -/
private def swipeNodes (s : Shell) (t : Theme) (width : Nat) : List Rendering.Node :=
  if s.swipe == 0 then [] else
  let u := unit s
  let size := 28*u
  let percent := min 100 s.swipe.natAbs
  let inset := min (width-min width size) (64*u*percent/100)
  let back := s.swipe < 0
  let x := if back then inset else width-size-inset
  let y := tabRow s width+(navRow s-size)/2
  let box : Box := {name := "swipe",x,y,w := size,h := size}
  let done := percent >= 100
  let lineY := height s width-edge s
  let fill := width*percent/100
  (if s.collapse == 0 then
    (if t.flat then rounded (if done then t.accent else t.ink) x y size size (size/2) ++
      lineIconAt t.base (if back then "back" else "forward") box (18*u)
    else [paint (if done then t.accent else t.ink) x y size size] ++
      iconAt s (if done then t.ink else t.base) (if back then "back" else "forward") box) else []) ++
    [paint t.ink (if back then 0 else width-fill) lineY fill (edge s)]

/-- The controls of the full chrome in theme `t`, with no edge. -/
private def controlNodes (s : Shell) (t : Theme) (width : Nat) (font : AddressFont := {}) : List Rendering.Node := Id.run do
  let u := unit s
  let row := tabRow s width
  let mut out := [paint t.back 0 0 width row,paint t.base 0 row width (navRow s)]
  out := out ++ [paint t.light 0 row width u]
  -- A pressed control (`s.pressed`) is sunken: dark face, light and dark edges swapped,
  -- and its icon one unit down and to the right.
  let down := fun (name : String) => s.pressed == name && pressable s name
  let face := fun (box : Box) => if down box.name then bevel s t t.back false box.x box.y box.w box.h
    else bevel s t t.base true box.x box.y box.w box.h
  let sink := fun (name : String) (box : Box) => if down name then {box with x := box.x+u,y := box.y+u} else box
  for box in boxes s width do
    match box.name.splitOn ":" with
    | ["tab",i] => out := out ++ tabNodes s t width box (i.toNat?.getD 0)
    | ["close",_] =>
      out := out ++ (if down box.name then bevel s t t.back false box.x box.y box.w box.h else []) ++
        iconAt s t.ink "close" (sink box.name box)
    | ["newTab"] => out := out ++ face box ++ iconAt s t.ink "newTab" (sink box.name box)
    | ["address"] => out := out ++ addressNodes font s t box
    | ["find"] => out := out ++ findNodes s t box
    | [name] =>
      if menuItemNames.contains name then
        let size := menuSize s width
        let label := menuLabel box.name
        let at_ := sink box.name box
        -- Raised, with the accent line along its top, as the active tab.
        out := out ++ face box ++ [paint t.accent (at_.x+2*u) (at_.y+2*u) (at_.w-4*u) u] ++
          text (if pressable s name then t.ink else t.dark) label (at_.x+(at_.w-min at_.w (label.length*6*size-size))/2) (at_.y+(at_.h-7*size)/2+u) size
      else if name == "tabs" then
        let at_ := sink box.name box
        out := out ++ face box ++
          text t.ink (toString s.tabs.size) (at_.x+(at_.w-5*dot s)/2) (at_.y+(at_.h-7*dot s)/2) (dot s)
      else
        let enabled := (name != "back" || s.canBack) && (name != "forward" || s.canForward)
        let shape := starShape s (if name == "reload" && s.loading then "stop" else name)
        out := out ++ face box ++
          iconAt s (if enabled then t.ink else t.dark) shape (sink box.name box)
    | _ => pure ()
  if !narrow s width then
    let label := toString s.pages
    let x := width-(label.length*charWidth s)-16*u
    let y := (row-7*dot s)/2+u
    out := out ++ bitmapNodes t.coin (icon "coin") 7 (x-10*dot s) y (dot s) ++ text t.coin label x y (dot s)
    -- The script engine of this page, left of the page count.
    if !s.script.isEmpty then
      out := out ++ text t.coin s.script (x-10*dot s-(s.script.length+2)*charWidth s) y (dot s)
  return out

/-- Colour `c` faded `p` percent of the way to `to`: the chrome has no alpha, and over
its own opaque face this is the same as `c` at opacity `1-p`. -/
private def mix (c to : Rendering.Color) (p : Nat) : Rendering.Color :=
  let f := Float.ofNat (min 100 p)/100
  ⟨c.r+(to.r-c.r)*f,c.g+(to.g-c.g)*f,c.b+(to.b-c.b)*f⟩
/-- The theme with every colour faded `p` percent into the chrome's face. -/
private def fade (t : Theme) (p : Nat) : Theme :=
  let m := fun c => mix c t.base p
  ⟨t.base,m t.light,m t.dark,m t.ink,m t.well,m t.wellInk,m t.back,m t.muted,m t.accent,m t.coin,m t.selected,m t.selectedInk,t.flat⟩

/-- The site part of an address: the host of `scheme://host/...`; a page of the browser
(`foafnaut://graph`, as `chrome://version`) and other addresses whole. -/
def domainOf (address : String) : String :=
  if (address.toList.take 9).map Char.toLower == WebRoute.foafnautPrefix then address else
  match address.splitOn "://" with
  | [_,rest] =>
    let host := (rest.splitOn "/").headD rest
    let host := (host.splitOn "?").headD host
    let host := (host.splitOn "#").headD host
    -- No user part: what follows the last `@`.
    (host.splitOn "@").getLastD host
  | _ => address

/-- The domain as the chrome folds: from where the address text starts in the bar, at
the bar's lettering size, to the middle of the strip in small lettering; it fades in. -/
private def domainNodes (s : Shell) (t : Theme) (width : Nat) (p : Nat) : List Rendering.Node :=
  let u := unit s
  let shown := domainOf s.address
  let size := lerp (dot s) (smallDot s) p
  let label := fit s shown (width-16*u)
  let wide := label.length*6*size
  let bar := ((boxes {s with collapse := 0} width).find? (·.name == "address")).getD ⟨"address",0,0,width,28*u⟩
  let x0 := bar.x+22*u
  -- The bar's text slides up with the bar (`nodes`); the domain leaves it and comes to rest.
  let y0 := bar.y+(bar.h-7*dot s)/2-(fullHeight s width-height s width)
  let x1 := (width-min width wide)/2
  let y1 := (stripHeight s-edge s-7*smallDot s)/2
  -- It shows only in the second half of the fold, after the controls have faded out, so
  -- the two texts never lie over each other half drawn.
  text (mix t.base t.ink (2*p-100)) label (lerp x0 x1 p) (lerp y0 y1 p) size

/-! ### The splash (start of the app)

The name and release over the first page while it loads, in the chrome's lettering: the
letters grow until they are too big to read while they fade out, over `splashMs`. With
reduced motion they only fade, over `splashReducedMs`. The values at a time are SMIL's
animation function (`Smil.valueAt`, values with keyTimes, linear), from the time since the
splash began, which the host sends; after its duration the splash has no nodes. -/
def splashMs : Nat := 600
def splashReducedMs : Nat := 200

def splashDuration (reduce : Bool) : Nat := if reduce then splashReducedMs else splashMs

/-- The growth (1 at the start) and the opacity at `ms`, or none once the splash is over.
Growth speeds up as it goes, as something coming at the viewer; the letters hold their
opacity for the first fifth. -/
def splashState (ms : Nat) (reduce : Bool) : Option (Float × Float) := do
  let dur := splashDuration reduce
  if ms ≥ dur then none
  let f := Float.ofNat ms/Float.ofNat dur
  let grow ← if reduce then some #[1] else
    Rendering.Smil.valueAt #[#[1],#[1.5],#[3],#[12]] (some #[0,0.4,0.75,1]) false f
  let opacity ← Rendering.Smil.valueAt #[#[1],#[1],#[0]] (some #[0,0.2,1]) false f
  return ((grow[0]?).getD 1,(opacity[0]?).getD 0)

/-- The ink of the splash: the blue of the about page's heading. -/
def splashColor : Rendering.Color := hex 24 64 120

private def faded (o : Float) : Rendering.Node → Rendering.Node
  | .paint item => .paint {item with primitive := {item.primitive with style := {item.primitive.style with fillOpacity := o}}}
  | node => node

/-- The chrome scene draws over the page: the touch menu, or the tap highlight of a link. The
chrome layer of a layers frame is the chrome's rows only, so such a frame is a plain frame. -/
def drawsOverPage (s : Shell) : Bool := popupShown s || s.linkPress.isSome

/-- Safari's tap highlight: while a finger is down on a link, a rounded box over the link in black
at 0.4 opacity (WebKit's default `-webkit-tap-highlight-color` on iOS, `RenderTheme::
tapHighlightColor`: black with alpha 0.4), so that the person sees that the tap was taken. -/
private def linkPressNodes (s : Shell) : List Rendering.Node :=
  match s.linkPress with
  | none => []
  | some (x,y,w,h) =>
    if w == 0 || h == 0 || popupShown s then [] else
    (rounded (hex 0 0 0) x y w h (min (4*unit s) (min w h/2))).map (faded 0.4)

/-- The splash at `ms` over the view of `rows` rows from page row `top`, `width` wide: the
label in the lettering, centred, about seven tenths of the width at the start. -/
def splashNodes (label : String) (ms width top rows : Nat) (reduce : Bool) : List Rendering.Node :=
  match splashState ms reduce with
  | none => []
  | some (grow,o) =>
    let columns := max 1 (label.length*6)
    let base := Float.ofNat (max 1 (min (width*7/10/columns) (rows/14)))
    let size := base*grow
    let w := Float.ofNat (columns-1)*size
    let h := 7*size
    let x := Float.ofNat width/2-w/2
    let y := Float.ofNat top+Float.ofNat rows/2-h/2
    [.group none ⟨size,0,0,size,x,y⟩ ((text splashColor label 0 0 1).map (faded o))]

#guard (splashState 0 false).map (·.1) == some 1 && (splashState 0 false).map (·.2) == some 1
#guard (splashState splashMs false).isNone && (splashState splashReducedMs true).isNone
#guard (splashNodes "Foafnaut 0.36.0" splashMs 800 0 500 false).isEmpty
#guard (splashNodes "Foafnaut 0.36.0" 0 800 0 500 false).length == 1
-- Reduced motion: no growth, and over sooner.
#guard (splashState 150 true).map (·.1) == some 1 && (splashNodes "F" 250 800 0 500 true).isEmpty
-- It grows and fades as it goes.
#guard match splashState 300 false, splashState 500 false with
  | some (g1,o1), some (g2,o2) => g1 < g2 && o2 < o1 | _, _ => false

/-- The touch menu as scene nodes (`popupBoxes`), drawn after the chrome and so over the page:
a shadow, the rounded list (corner radius 13 logical pixels, as UIKit's menus), the title in
the secondary colour, a hairline above each row, the pressed row darker. Colours of the iOS
system palette, light or dark as the chrome's theme. -/
private def popupNodes (s : Shell) (width : Nat) (font : AddressFont) : List Rendering.Node :=
  if !popupShown s then [] else
  let u := unit s
  let dark := s.theme == "dark" || s.theme == "arcade" || (s.theme != "light" && s.theme != "classic" && s.dark)
  let body := if dark then hex 44 44 46 else hex 242 242 247
  let shadow := if dark then hex 10 10 12 else hex 190 190 196
  let ink := if dark then hex 255 255 255 else hex 0 0 0
  let secondary := if dark then hex 152 152 157 else hex 110 110 115
  let line := if dark then hex 72 72 74 else hex 198 198 200
  let down := if dark then hex 64 64 66 else hex 209 209 214
  let w := popupWidth s width
  let h := popupHeight s
  let r := 13*u
  let size := dot s
  let small := smallDot s
  let titleNodes := addressText font secondary (popupTitle s width) (s.popupX+16*u)
    (s.popupY+(popupTitleHeight s-min (popupTitleHeight s) (7*small))/2) small
  let rows := ((popupBoxes s width).drop 1).flatMap fun (name,x,y,bw,bh) =>
    (if s.pressed == name then [paint down x y bw bh] else []) ++
    [paint line x y bw (max 1 (u/2))] ++
    addressText font ink (popupRowLabel s name) (x+16*u) (y+(bh-min bh (7*size))/2) size
  rounded shadow (s.popupX+2*u) (s.popupY+3*u) w h r ++ rounded body s.popupX s.popupY w h r ++ titleNodes ++ rows

/-- The chrome as scene nodes. It is drawn over the page. With `collapse` above 0 it is
folding: the controls slide up and fade into the chrome's face over the first half of the
fold, the chrome is shorter (`height`), and the domain shrinks to the middle of the strip
and fades in over the second half. -/
def nodes (s : Shell) (width : Nat) (font : AddressFont := {}) : List Rendering.Node :=
  let t := themeOf s
  let controlNodes := fun (s : Shell) (t : Theme) (width : Nat) =>
    if t.flat then flatControlNodes s t width font else controlNodes s t width font
  if s.collapse == 0 then linkPressNodes s ++ controlNodes s t width ++ edgeNodes s t width ++ swipeNodes s t width ++ popupNodes s width font else
  let p := min 100 s.collapse
  let lift := fullHeight s width-height s width
  let slide : Rendering.Transform := ⟨1,0,0,1,0,-(Float.ofNat lift)⟩
  -- From half way the controls have faded into the face (`fade` at 100%): not drawn.
  [paint t.base 0 0 width (height s width)] ++
    (if p < 50 then [.group none slide (controlNodes {s with collapse := 0} (fade t (2*p)) width)] else []) ++
    linkPressNodes s ++ domainNodes s t width p ++ edgeNodes s t width ++ swipeNodes s t width ++ popupNodes s width font

/-- The page's part of the window: rows from the chrome's bottom to the window's. -/
def pageClip (s : Shell) (width height' : Nat) : Rendering.ClipRect :=
  ⟨0,Float.ofNat (height s width),Float.ofNat width,Float.ofNat height'-Float.ofNat (height s width),Rendering.identity⟩

/-- Put a page rendered below the chrome and the chrome into one scene. The page is clipped to its part of the window
(`pageClip`), so no page ink reaches the chrome (`compose_page_clipped`). -/
def compose (s : Shell) (page : Rendering.Scene) (width height' : Nat) (font : AddressFont := {}) : Rendering.Scene :=
  let top := Float.ofNat (height s width)-Float.ofNat s.scroll
  let shift : Rendering.Transform := ⟨1,0,0,1,0,top⟩
  {page with
    height := height'
    mapping := {page.mapping with viewportHeight := Float.ofNat height'}
    tree := [.clipped none Rendering.identity (pageClip s width height') [.group none shift page.tree]] ++ nodes s width font
    links := Rendering.moveLinks (· + top) page.links}

/-- Security: every primitive of the page in a composed frame carries the page's part
of the window as a clip, so its ink can not paint the chrome. -/
theorem composeWithFont_page_clipped (font : AddressFont) (s : Shell) (page : Rendering.Scene) (width height' : Nat)
    (parent : Rendering.Transform) (groups : List (Option String)) (item : Rendering.PaintItem)
    (node : Rendering.Node) (head : (compose s page width height' font).tree.head? = some node)
    (h : item ∈ node.lower parent groups) :
    (pageClip s width height').lowerUnder parent ∈ item.primitive.clips := by
  have e : node = .clipped none Rendering.identity (pageClip s width height')
      [.group none ⟨1,0,0,1,0,Float.ofNat (height s width)-Float.ofNat s.scroll⟩ page.tree] := by
    simp only [compose, List.cons_append, List.head?_cons, Option.some.injEq] at head
    exact head.symm
  subst e
  exact Rendering.lower_clipped _ _ _ _ _ _ _ h

theorem compose_page_clipped (s : Shell) (page : Rendering.Scene) (width height' : Nat)
    (parent : Rendering.Transform) (groups : List (Option String)) (item : Rendering.PaintItem)
    (node : Rendering.Node) (head : (compose s page width height').tree.head? = some node)
    (h : item ∈ node.lower parent groups) :
    (pageClip s width height').lowerUnder parent ∈ item.primitive.clips :=
  composeWithFont_page_clipped {} s page width height' parent groups item node head h

#print axioms composeWithFont_page_clipped

/-- The page under the chrome keeps every link of the page, moved down by the chrome less
the scroll and nothing else (`LinkTheorems.moveLinks_getElem`; issue 1268). -/
theorem compose_links (s : Shell) (page : Rendering.Scene) (width height' : Nat) :
    (compose s page width height').links =
      Rendering.moveLinks (· + (Float.ofNat (height s width)-Float.ofNat s.scroll)) page.links := rfl

/-! ### Editing the address -/

/-- The longest address the bar takes. It was 2048 until 2026-12-07, when the owner could not
paste a long address on the iPhone ("well I can't paste your giant url into the textarea");
a paste that makes the field longer than this is refused. Browsers take longer URLs (WebKit
and Chromium keep URLs of megabytes); 8192 covers the long addresses of search and map sites. -/
def maxAddress : Nat := 8192

/-- The character index of a press at `x` (backing pixels) in the address field of a window
`width` wide (issue 1473): the cluster start nearest to it by the shaped advances
(`AddressView.indexAt`), or the nearest monospace cell. -/
def addressIndexAt (font : AddressFont) (s : Shell) (width x : Nat) : Nat :=
  let u := unit s
  let size := dot s
  match (boxes s width).find? (·.name == "address") with
  | none => s.cursor
  | some box =>
    let textX := box.x+22*u
    let room := box.w-28*u-addressStatusWidth s box
    let cutEnd := (s.loading || s.loadFailed) && !s.focused
    match addressView font s.address room size cutEnd with
    | some v => v.indexAt textX x
    | none =>
      let shown := shownAddress s room
      let c := min shown.length ((x+3*size-textX)/(6*size))
      if cutEnd then min c s.address.length else min s.address.length (c+s.address.length-shown.length)

/-- The start and the end of the selection. -/
def Shell.lo (s : Shell) : Nat := min s.anchor s.cursor
def Shell.hi (s : Shell) : Nat := max s.anchor s.cursor
def Shell.selected (s : Shell) : String :=
  String.ofList ((s.address.toList.take s.hi).drop s.lo)

private def snapshot (s : Shell) : Snapshot := ⟨s.address,s.cursor,s.anchor⟩
private def restore (s : Shell) (v : Snapshot) : Shell :=
  {s with address := v.address,cursor := min v.cursor v.address.length,anchor := min v.anchor v.address.length}

/-- Put the cursor at `i`. With `extend` the anchor stays, so the selection grows or shrinks. -/
private def moveTo (s : Shell) (i : Nat) (extend : Bool) : Shell :=
  let i := min i s.address.length
  {s with cursor := i,anchor := if extend then s.anchor else i,typing := false}

/-- The text from `lo` to `hi` becomes `text`. The state before is the undo step,
except that typing after typing stays in one step. -/
private def replaceRange (s : Shell) (lo hi : Nat) (text : String) (typing : Bool) : Shell :=
  let chars := s.address.toList
  let next := String.ofList (chars.take lo) ++ text ++ String.ofList (chars.drop hi)
  if next.length > maxAddress || next == s.address then s else
  let undo := if typing && s.typing then s.undo else some (snapshot s)
  {s with address := next,cursor := lo+text.length,anchor := lo+text.length,undo,redo := none,typing}

/-- Only printable characters go into the address; a line break and the white space
around it go away, so a pasted address that wraps reads as one line. -/
def clean (value : String) : String :=
  let lines := (value.splitOn "\n").flatMap (·.splitOn "\r")
  let joined := if lines.length > 1
    then (String.join (lines.map (fun line => line.trimAscii.toString))).trimAscii.toString else value
  String.ofList (joined.toList.filter (fun c => c.toNat >= 32 && c.toNat != 127))

/-- A press in the address field at `x` puts the caret there (`addressIndexAt`); with
`extend` (Shift) the anchor stays, so the selection grows or shrinks. -/
def Shell.placeAt (s : Shell) (font : AddressFont) (width x : Nat) (extend : Bool := false) : Shell :=
  {moveTo s (addressIndexAt font s width x) extend with menu := false, context := "", popupField := ""}

/-- Typed text replaces the selection, as in any text field. -/
def Shell.typed (s : Shell) (value : String) : Shell :=
  let text := clean value
  if text.isEmpty then s else {replaceRange s s.lo s.hi text true with menu := false, context := "", popupField := ""}

/-- The selection set by index, as a text input system sets it (UIKit `setSelectedTextRange:`,
issue 1473): `anchor` and `cursor` count Unicode scalar values, as `cursor` does everywhere in
this field, and are clamped to the address. The next typed text is a new undo step. -/
def Shell.select (s : Shell) (anchor cursor : Nat) : Shell :=
  let size := s.address.length
  {s with anchor := min anchor size,cursor := min cursor size,typing := false,menu := false,context := "", popupField := ""}

/-- The text between indexes `a` and `b` (either order, clamped) becomes `value`, cleaned as
typed text is (UIKit `replaceRange:withText:`, issue 1473). An empty `value` deletes the range. -/
def Shell.replaceAt (s : Shell) (a b : Nat) (value : String) : Shell :=
  let size := s.address.length
  {replaceRange s (min (min a b) size) (min (max a b) size) (clean value) true with menu := false,context := "", popupField := ""}

/-- Says: the selection that `select` sets is inside the address. Does not say: that it is on
a grapheme cluster boundary (a text input system may put it inside one, as UIKit can). -/
theorem Shell.select_inside (s : Shell) (anchor cursor : Nat) :
    (s.select anchor cursor).cursor ≤ s.address.length ∧ (s.select anchor cursor).anchor ≤ s.address.length := by
  simp [Shell.select, Nat.min_le_right]

#print axioms Shell.select_inside

private def wordChar (c : Char) : Bool := c.isAlphanum || c.toNat > 127
/-- Option-Left: past the separators before `i`, then past the word. -/
def wordStart (value : String) (i : Nat) : Nat :=
  let before := (value.toList.take i).reverse
  let gap := (before.takeWhile (!wordChar ·)).length
  let word := ((before.drop gap).takeWhile wordChar).length
  i-gap-word
/-- Option-Right: past the separators after `i`, then past the word. -/
def wordEnd (value : String) (i : Nat) : Nat :=
  let after := value.toList.drop i
  let gap := (after.takeWhile (!wordChar ·)).length
  let word := ((after.drop gap).takeWhile wordChar).length
  min value.length (i+gap+word)

/-- The run of characters around index `i` that a double tap or a double click selects: the
characters of the same class as the one at `i` (a word character, or a separator), or as the
one before `i` when `i` is at the end. Answers (start, end); (i, i) for an empty address. -/
def wordRunAt (value : String) (i : Nat) : Nat × Nat :=
  let chars := value.toList
  let i := min i chars.length
  match chars[i]? <|> (if i > 0 then chars[i-1]? else none) with
  | none => (i, i)
  | some c =>
    let k := wordChar c
    let here := if i < chars.length then i else i-1
    let before := ((chars.take here).reverse.takeWhile (fun d => wordChar d == k)).length
    let after := ((chars.drop here).takeWhile (fun d => wordChar d == k)).length
    (here-before, here+after)

#guard wordRunAt "https://www.w3.org/" 10 == (8, 11)
#guard wordRunAt "https://www.w3.org/" 5 == (5, 8)
#guard wordRunAt "https://www.w3.org/" 19 == (18, 19)
#guard wordRunAt "" 3 == (0, 0)

/-- A press in the address field of a field that has the focus, with `clicks` the number of
taps or clicks in the sequence (UIKit `UITouch.tapCount`; the click count of a mouse press).
Boring mode follows the platform convention (CLAUDE.md, owner, 2026-12-07: "Boring mode: on"):
- 1: the caret goes to the press (`placeAt`). The first tap or click on a field without the
  focus selects all of its text; that is the focus step (`Shell.focus`), not this function.
  Safari on iOS and Firefox on the desktop do both.
- 2: the word at the press is selected (UIKit text interaction: a double tap selects a word;
  Firefox: a double click selects a word, `layout.word_select`).
- 3 or more: all the text is selected (UIKit: a triple tap selects the paragraph, which is the
  whole one-line field; Firefox: a triple click selects the line).
`extend` (Shift) applies to one click only. -/
def Shell.placeClicks (s : Shell) (font : AddressFont) (width x clicks : Nat) (extend : Bool := false) : Shell :=
  if clicks ≥ 3 then
    {s with anchor := 0, cursor := s.address.length, typing := false, menu := false, context := "", popupField := ""}
  else if clicks == 2 then
    let (lo, hi) := wordRunAt s.address (addressIndexAt font s width x)
    {s with anchor := lo, cursor := hi, typing := false, menu := false, context := "", popupField := ""}
  else s.placeAt font width x extend

/-- A tap on a touch screen in the focused address field (issue 1473): one tap on the caret, or
inside a selection that is not the whole address, opens the edit menu (`openFieldPopup`), as a
tap on the insertion point or the selection of a UIKit text field shows its edit menu. Any other
tap is `placeClicks`, so the tap after the focusing tap (all selected) still places the caret. -/
def Shell.placeTouch (s : Shell) (font : AddressFont) (width x clicks : Nat) (extend touch boring : Bool) : Shell :=
  let at_ := addressIndexAt font s width x
  let onSelection := if s.lo < s.hi then s.lo ≤ at_ && at_ ≤ s.hi && !(s.lo == 0 && s.hi == s.address.length)
    else at_ == s.cursor
  if touch && clicks == 1 && !extend && onSelection && s.focused then s.openFieldPopup boring width x
  else s.placeClicks font width x clicks extend

/-- Says: a mouse click (no touch) in the field never opens the edit menu. -/
theorem Shell.placeTouch_mouse (s : Shell) (font : AddressFont) (width x clicks : Nat) (extend boring : Bool) :
    s.placeTouch font width x clicks extend false boring = s.placeClicks font width x clicks extend := by
  simp [Shell.placeTouch]

/-- Says: a triple tap selects the whole address. Does not say: anything of the drawing. -/
theorem Shell.placeClicks_three (s : Shell) (font : AddressFont) (width x : Nat) (extend : Bool) :
    (s.placeClicks font width x 3 extend).anchor = 0 ∧
      (s.placeClicks font width x 3 extend).cursor = s.address.length := by
  simp [Shell.placeClicks]

#print axioms Shell.placeClicks_three

/-- Left and Right move, and Delete removes, one extended grapheme cluster (UAX #29): an
emoji sequence (ZWJ, skin tone, flag, keycap) or a letter with its marks is one step. -/
def graphemeBefore (value : String) (i : Nat) : Nat :=
  let breaks := L4Factoidal.Unicode.Segmentation.graphemeBreaks value.toList.toArray
  breaks.foldl (fun best b => if b < i then max best b else best) 0
def graphemeAfter (value : String) (i : Nat) : Nat :=
  let breaks := L4Factoidal.Unicode.Segmentation.graphemeBreaks value.toList.toArray
  breaks.foldl (fun best b => if b > i then min best b else best) value.length

-- A family (three people joined by ZWJ) is one step; plain letters are one each.
private def family : String := String.ofList ([0x61,0x1F468,0x200D,0x1F469,0x200D,0x1F467,0x62].map Char.ofNat)
#guard graphemeBefore family 6 == 1 && graphemeAfter family 1 == 6 && graphemeAfter family 6 == 7
#guard graphemeBefore "abc" 2 == 1 && graphemeAfter "abc" 2 == 3 && graphemeBefore "abc" 0 == 0

/-- Modifier bits of a key event: 1 Shift, 2 Command, 4 Option, 8 Control. -/
def shiftBit : Nat := 1
def commandBit : Nat := 2
def optionBit : Nat := 4
def controlBit : Nat := 8
private def has (modifiers bit : Nat) : Bool := modifiers / bit % 2 == 1

/-- The text caret's blink (issue https://github.com/danbri/factoidal-core/issues/1578): the
time of each phase (shown, then hidden) in ms, and the time after the last input when the blink
stops with the caret shown. `periodMs` is the host's platform rate when it has one (0: none).
Defaults: macOS 530 ms with no stop, as AppKit text fields; other hosts 600 ms (GTK
`gtk-cursor-blink-time` 1,200 ms for a whole cycle) and a stop after 10 s
(`gtk-cursor-blink-timeout`). -/
def caretTiming (platform : String) (periodMs : Nat) : Nat × Option Nat :=
  let period := if periodMs > 0 then periodMs else if platform == "mac" then 530 else 600
  (max 100 period, if platform == "mac" then none else some 10000)

/-- Whether the caret is shown `elapsedMs` after the last input or focus change, and the time
(ms from that input) of its next change; `none` when it does not change again. The caret shows
at once after an input, so a person sees where the text goes. In a window that is not the key
window the caret is hidden and does not blink. After the stop time it stays shown, with no more
frames: a field at rest costs no frames (`skills/rendering-performance`). -/
def caretBlink (platform : String) (periodMs elapsedMs : Nat) (windowKey : Bool) : Bool × Option Nat :=
  if !windowKey then (false, none) else
  let (period, stop) := caretTiming platform periodMs
  match stop with
  | some t => if elapsedMs ≥ t then (true, none) else
    let phase := elapsedMs / period
    let next := (phase + 1) * period
    (phase % 2 == 0, some (if next ≥ t then t else next))
  | none =>
    let phase := elapsedMs / period
    (phase % 2 == 0, some ((phase + 1) * period))

/-- Says: the caret is shown at the moment of an input, in a key window. -/
theorem caretBlink_shown_at_input (p : String) (period : Nat) :
    (caretBlink p period 0 true).1 = true := by
  unfold caretBlink caretTiming
  by_cases hp : p = "mac" <;> simp [hp]

/-- Says: after the stop time the caret stays shown and asks for no more frames. Does not say
that every platform has a stop time (macOS has none). -/
theorem caretBlink_rest (p : String) (period elapsed : Nat) (h : elapsed ≥ 10000) (hp : p ≠ "mac") :
    caretBlink p period elapsed true = (true, none) := by
  simp [caretBlink, caretTiming, hp, h]

/-- Says: in a window that is not the key window the caret is hidden and needs no frames. -/
theorem caretBlink_not_key (p : String) (period elapsed : Nat) :
    caretBlink p period elapsed false = (false, none) := by
  simp [caretBlink]

#guard caretBlink "mac" 0 0 true == (true, some 530)
#guard caretBlink "mac" 0 600 true == (false, some 1060)
#guard caretBlink "other" 0 9000 true == (false, some 9600) && caretBlink "other" 0 9900 true == (true, some 10000)
#guard caretBlink "other" 0 10000 true == (true, none)

/-- Tab in the focused address bar (issue https://github.com/danbri/factoidal-core/issues/1578):
sequential focus navigation (HTML §6.6.5) leaves the browser's chrome for the page, as in
Firefox. `some backward`: the bar gives up the focus and the page focuses its first (Tab) or
last (Shift-Tab) focusable area. `none` for any other key, or Tab with Command, Option or
Control (tab and window shortcuts). `code` is the macOS key code (48 is Tab). -/
def tabFromAddress (code modifiers : Nat) : Option Bool :=
  if code == 48 && !has modifiers commandBit && !has modifiers optionBit && !has modifiers controlBit
  then some (has modifiers shiftBit) else none

/-- macOS key codes that edit: delete, forward delete, left, right, up, down, home,
end. Shift extends the selection; Option moves or deletes by word; Command moves to
the end of the line. With a selection, delete removes it, and left or right with no
Shift goes to its start or end. -/
def Shell.key (s : Shell) (code : Nat) (modifiers : Nat := 0) : Shell :=
  -- A key closes the address menu, as typing does.
  let s := {s with menu := false, context := "", popupField := ""}
  let extend := has modifiers shiftBit
  let word := has modifiers optionBit
  let line := has modifiers commandBit
  let size := s.address.length
  match code with
  | 51 =>
    if s.lo < s.hi then replaceRange s s.lo s.hi "" false
    else if s.cursor == 0 then s
    else replaceRange s (if line then 0 else if word then wordStart s.address s.cursor else graphemeBefore s.address s.cursor) s.cursor "" false
  | 117 =>
    if s.lo < s.hi then replaceRange s s.lo s.hi "" false
    else if s.cursor >= size then s
    else replaceRange s s.cursor (if line then size else if word then wordEnd s.address s.cursor else graphemeAfter s.address s.cursor) "" false
  | 123 =>
    if !extend && s.lo < s.hi && !word && !line then moveTo s s.lo false
    else moveTo s (if line then 0 else if word then wordStart s.address s.cursor else graphemeBefore s.address s.cursor) extend
  | 124 =>
    if !extend && s.lo < s.hi && !word && !line then moveTo s s.hi false
    else moveTo s (if line then size else if word then wordEnd s.address s.cursor else graphemeAfter s.address s.cursor) extend
  | 115 | 126 => moveTo s 0 extend
  | 119 | 125 => moveTo s size extend
  | _ => s

/-- `edit` for every action but `menu`, before it closes the menu. -/
def Shell.editStep (s : Shell) (action : String) (text : String) : Shell × Option String :=
  match action with
  | "focus" =>
    let value := String.ofList (text.toList.take maxAddress)
    ({s with address := value,cursor := value.length,anchor := 0,undo := none,redo := none,typing := false,focused := true},none)
  | "pasteGo" =>
    let value := String.ofList ((clean text).trimAscii.toString.toList.take maxAddress)
    if value.isEmpty then (s,none) else
    ({s with address := value,cursor := value.length,anchor := value.length,undo := some (snapshot s),redo := none,typing := false},some value)
  | "selectAll" => ({s with anchor := 0,cursor := s.address.length,typing := false},none)
  | "copy" => (s,if s.lo < s.hi then some s.selected else none)
  | "cut" => if s.lo < s.hi then (replaceRange s s.lo s.hi "" false,some s.selected) else (s,none)
  | "paste" => let value := clean text; (if value.isEmpty then s else replaceRange s s.lo s.hi value false,none)
  | "undo" => match s.undo with
    | some v => ({restore s v with undo := none,redo := some (snapshot s),typing := false},none)
    | none => (s,none)
  | "redo" => match s.redo with
    | some v => ({restore s v with redo := none,undo := some (snapshot s),typing := false},none)
    | none => (s,none)
  | _ => (s,none)

/-- An edit command from the menu or a key, and the text it puts on the clipboard. Every
edit but `menu` closes the address menu. `menu` opens it on a focused bar; `closeMenu`
closes it. `pasteGo` puts the clipboard `text` in the bar, cleaned as a paste is, and
answers the address to go to (`none` for a clipboard with no text). -/
def Shell.edit (s : Shell) (action : String) (text : String := "") : Shell × Option String :=
  if action == "menu" then ({s with menu := s.focused, context := "", popupField := ""},none) else
  let step := s.editStep action text
  ({step.1 with menu := false, context := "", popupField := ""},step.2)

/-- The address menu opens only on a focused bar, and any other edit closes it. -/
theorem edit_menu (s : Shell) : (s.edit "menu").1.menu = s.focused := by
  simp [Shell.edit]

theorem edit_closes (s : Shell) (action text : String) (h : action ≠ "menu") :
    (s.edit action text).1.menu = false := by
  simp [Shell.edit, h]

/-- Every edit closes the context menu, `menu` (the address menu) included. -/
theorem edit_closes_context (s : Shell) (action text : String) :
    (s.edit action text).1.context = "" := by
  unfold Shell.edit; split <;> rfl

/-- What the host does for one button of the address menu: `action` is "copy" or "paste",
`rect` the button in window CSS pixels `(x,y,w,h)` (backing pixels over `scale`, rounded
out), and `text` for "copy" the address to write. A web host runs the action inside the
tap that lifts on the rectangle, since the clipboard wants a user gesture. -/
structure MenuAction where
  action : String
  control : String
  rect : Nat × Nat × Nat × Nat
  text : Option String := none
  deriving Repr, BEq

/-- The address the menu copies: the whole text of the bar, as Lean cleans a paste. -/
def copyText (s : Shell) : String := clean s.address

/-- What a button of a menu asks the host to do: "copy" (write `text`), "paste", and for the
context menu "openTab" (open `text` in a new tab), "back", "forward", "reload", "viewSource"
and "copySelection" (copy the page's selection). A button that is not pressable (Back with no
page before) asks nothing. -/
def menuItemAction (s : Shell) (name : String) : Option (String × Option String) :=
  if !pressable s name then none else
  match name with
  | "copyAddress" => some ("copy",some (copyText s))
  | "pasteGo" => some ("paste",none)
  | "openLinkTab" => some ("openTab",some s.contextLink)
  | "copyLink" => some ("copy",some s.contextLink)
  | "menuBack" => some ("back",none)
  | "menuForward" => some ("forward",none)
  | "menuReload" => some ("reload",none)
  | "menuSource" => some ("viewSource",none)
  | "menuCopy" => some ("copySelection",none)
  | _ => none

/-- The action table of the shown menu, for `width` backing pixels; empty with the menu
closed or the chrome folded. -/
def menuActions (s : Shell) (width : Nat) : List MenuAction :=
  if !menuShown s then [] else
  let u := unit s
  let css := fun (b : Box) => (b.x/u,b.y/u,(b.x+b.w+u-1)/u-b.x/u,(b.y+b.h+u-1)/u-b.y/u)
  (boxes s width).filterMap fun b =>
    (menuItemAction s b.name).map fun (action,text) => {action,control := b.name,rect := css b,text}

/-- A closed menu gives the host no actions: a tap can not copy or paste. -/
theorem menuActions_closed (s : Shell) (width : Nat) (h : s.menu = false) (hc : s.context = "") :
    menuActions s width = [] := by
  simp [menuActions, menuShown, h, hc]

def MenuAction.json (a : MenuAction) : JSON.Json :=
  let n := fun (v : Nat) => JSON.Json.number (toString v)
  .object ([("action",.string a.action),("control",.string a.control),
    ("rect",.array [n a.rect.1,n a.rect.2.1,n a.rect.2.2.1,n a.rect.2.2.2])] ++
    (match a.text with | some t => [("text",.string t)] | none => []))

/-- Labels and effects for the desktop popup. This uses a temporary shell, so
dismissing the host popup does not edit or focus the live address field. -/
def nativePopupItems (s : Shell) (control link : Option String) (selection : Bool) :
    List (String × String × Option String) :=
  let menu := if opensMenu control "context" false then
      some (({s with focused := true}).edit "menu").1
    else if control.isNone then some (s.openContext link selection) else none
  menu.toList.flatMap fun openState =>
    (menuItems openState).filterMap fun name => do
      let (action,text) ← menuItemAction openState name
      if ["copy", "copySelection", "openTab", "viewSource"].contains action then
        some (menuLabel name, action, text)
      else none

/-- The native context menu of a right click or Control-click on the page while a text control
of the page has the focus and no link is under the press (issue
https://github.com/danbri/factoidal-core/issues/1578): the rows of the phones' edit menu for a
page control (`pageEditRows`: Select All, Paste), each with action "pageTextEdit" and the edit
("selectAll" or "paste") that the host gives the control. Cut and Copy are not offered: the
engine does not hold the control's selection (https://github.com/danbri/factoidal-core/issues/1518). -/
def nativePageEditItems (boring : Bool) : List (String × String × Option String) :=
  pageEditRows.filterMap fun name =>
    (fieldAction name).map fun (_, edit) => (popupLabel boring name, "pageTextEdit", some edit)

/-- Says: the text field menu of the desktop has the same rows as the phones' (`pageEditRows`). -/
theorem nativePageEditItems_rows (boring : Bool) :
    (nativePageEditItems boring).map (·.2.2) = [some "selectAll", some "paste"] := by
  simp [nativePageEditItems, pageEditRows, fieldAction]

/-- On a touch platform (iOS) a long press on a link has no click to follow it beside the menu,
so the menu's first item opens the link in this tab, as phone browsers do; other items as
`nativePopupItems`. -/
def touchPopupItems (platform : String) (boring : Bool) (items : List (String × String × Option String))
    (link : Option String) : List (String × String × Option String) :=
  let items := match platform, link with
    | "ios", some href => if items.any (·.2.1 == "openTab") then ("Open link","open",some href) :: items else items
    | _, _ => items
  -- Boring mode on iOS: Safari's labels of its link menu ("Open", "Open in New Tab", "Copy Link").
  if boring && platform == "ios" then items.map fun (label, action, text) =>
    (match action, text with
      | "open", _ => "Open"
      | "openTab", _ => "Open in New Tab"
      | "copy", some href => if link == some href then "Copy Link" else label
      | _, _ => label, action, text)
  else items

#guard touchPopupItems "ios" false (nativePopupItems {} none (some "https://example.test/") false) (some "https://example.test/") ==
  [("Open link","open",some "https://example.test/"),("Open link in new tab","openTab",some "https://example.test/"),
   ("Copy link address","copy",some "https://example.test/")]
#guard touchPopupItems "ios" true (nativePopupItems {} none (some "https://example.test/") false) (some "https://example.test/") ==
  [("Open","open",some "https://example.test/"),("Open in New Tab","openTab",some "https://example.test/"),
   ("Copy Link","copy",some "https://example.test/")]
#guard touchPopupItems "mac" true [("View source","viewSource",none)] (some "https://example.test/") == [("View source","viewSource",none)]
#guard touchPopupItems "ios" true [("View source","viewSource",none)] none == [("View source","viewSource",none)]

theorem nativePopupItems_other_control (s : Shell) (name : String) (link : Option String) (selection : Bool)
    (other : name ≠ "address") : nativePopupItems s (some name) link selection = [] := by
  simp [nativePopupItems, opensMenu, other]

#print axioms nativePopupItems_other_control

#guard nativePopupItems {address := "https://example.test/"} (some "address") none false ==
  [("Copy address","copy",some "https://example.test/")]
#guard nativePopupItems {} (some "reload") none true == []
#guard nativePopupItems {} none none false == [("View source","viewSource",none)]
#guard nativePopupItems {} none none true == [("View source","viewSource",none),("Copy","copySelection",none)]
#guard nativePopupItems {} none (some "https://example.test/") true ==
  [("Open link in new tab","openTab",some "https://example.test/"),
   ("Copy link address","copy",some "https://example.test/"),("Copy","copySelection",none)]

/-- The menu commands that act on the address bar when it has the focus. -/
def addressCommands : List String := ["copy","selectAll","cut","paste","undo","redo"]

/-- The edit commands that act on a focused text control of the page (issue
https://github.com/danbri/factoidal-core/issues/1578): Paste types the clipboard's text into the
control, Select All selects its value. Copy, Cut, Undo and Redo of a page control are not here
yet: they act on the page's selection. -/
def controlCommands : List String := ["paste","selectAll"]

/-- Where an edit command acts (issue https://github.com/danbri/factoidal-core/issues/1578):
"address" when the address bar has the focus; "control" for a command of `controlCommands`
when a text control of the page has the focus (`pageText`); else paste goes to the address bar
and the other commands act on the page ("page"). -/
def editTarget (action : String) (addressFocused pageText : Bool) : String :=
  if addressCommands.contains action && addressFocused then "address"
  else if controlCommands.contains action && pageText then "control"
  else if action == "paste" then "address"
  else "page"

/-- Says: when the address bar has the focus, an edit command acts on it. Does not say which
field a person sees as focused; the host gives that fact. -/
theorem editTarget_address (a : String) (p : Bool) (h : addressCommands.contains a = true) :
    editTarget a true p = "address" := by
  rw [editTarget, h]; rfl

/-- Says: Paste with a page text control focused, and the address bar not focused, goes to the
control (the defect of issue 1578 was paste into the address bar here). -/
theorem editTarget_paste_control : editTarget "paste" false true = "control" := by decide

/-! ### What an address and a link mean -/

inductive Go where
  | page (url : String)
  /-- `:open URL`, typed: the person asks for the system to open the address. -/
  | system (url : String)
  | command (name : String) (argument : String)
  /-- Words that are not an address. They go to no one: the browser's own search page
  shows them, unless a search engine was chosen in Settings (`routeAddress`). -/
  | search (words : String)
  deriving Repr, BEq

/-- The FOAF graph is a page of the browser, so it goes into the session history of the
tab it opens in, and back leaves it (issue 1268). The host draws this URL with the graph app. -/
def graphURL : String := "foafnaut://graph"

/-- Where the keyboard focus goes when a page commits in a tab (issue 1077), as Chrome,
Firefox and Safari do it: to the page, so a game or a page with keyboard shortcuts takes keys
at once. The address bar keeps the focus only when the person typed in it after the
navigation started (`typedSince`: their typing is not taken away), and takes it for a new
tab page (`newTab`) or `about:blank`, where the next thing to do is to type an address.
The answer is `"address"` or `"page"`. -/
def focusOnCommit (url : String) (newTab addressFocused typedSince : Bool) : String :=
  if newTab || url == "about:blank" then "address"
  else if addressFocused && typedSince then "address"
  else "page"

/-- Says: a page that is not a new tab page and not `about:blank` gets the focus when it
commits, unless the person typed in the address bar during its load. Does not say: that the
page then gives the focus to an element (that is the page's `autofocus` and scripts). -/
theorem focusOnCommit_page (url : String) (focused : Bool) (h : url ≠ "about:blank") :
    focusOnCommit url false focused false = "page" := by
  simp [focusOnCommit, h]

/-- Says: the person's typing in the address bar during a load is kept: the bar keeps the
focus. -/
theorem focusOnCommit_typing (url : String) (newTab : Bool) :
    focusOnCommit url newTab true true = "address" := by
  unfold focusOnCommit; split <;> rfl

#guard focusOnCommit "file:///particle-rex.html" false true false == "page"
#guard focusOnCommit "about:blank" false false false == "address"
#guard focusOnCommit "https://example.org/" true false false == "address"

/-- A browser command. `graph` is the graph page, not a command. -/
def command (name argument : String) : Go :=
  if name == "graph" && argument.isEmpty then .page graphURL else .command name argument

/-- An href: a `foafnaut://` command, or a page. No host goes to the system (WebRoute). -/
def link (href : String) : Go :=
  if href.startsWith "foafnaut:" then
    -- the canonical `foafnaut://NAME/ARGUMENT` and the older `foafnaut:NAME/ARGUMENT`
    match ((String.ofList (WebRoute.pageRest (href.drop 9).toString.toList)).splitOn "/") with
    | [name,argument] => command name argument
    | [name] => command name ""
    | _ => .command "help" ""
  else .page href

private def encodeQuery := WebRoute.encodeQuery

/-- The bar reads a `:command`, a URL, or words. There is no default search engine (owner,
2026-11-16): words are `.search`, which sends nothing anywhere by itself. -/
def submit (input : String) : Go :=
  let value := input.trimAscii.toString
  if value.startsWith ":" then
    match ((value.drop 1).toString.splitOn " ").filter (· != "") with
    -- `:sparql QUERY` keeps the whole rest of the line, encoded (WebSparql).
    | "sparql" :: _ :: _ =>
      command "sparql" ("q=" ++ encodeQuery ((((value.drop 1).toString.trimAscii.toString.drop 6).toString).trimAscii.toString))
    | [name] => command name ""
    | ["open",url] => .system url
    | name::argument::_ => command name argument
    | [] => .command "help" ""
  else if (value.splitOn "://").length > 1 || value.startsWith "file:" || value.startsWith "about:" then link value
  else if !value.contains ' ' && value.contains '.' then link ("https://" ++ value)
  else .search value

/-- An address typed in the bar is not the press of a button on a page: a route to the
system becomes the Outside page. -/
def typedRoute : WebRoute.Route → WebRoute.Route
  | .system u => .outside u
  | r => r

/-- Words typed in the bar. With no search engine chosen, the browser's own search page
(`WebRoute.searchPageURL`), which nothing outside the browser sees. With one chosen in
Settings, its address for the words, routed as any typed address: in the tab when the
browser can read it, else the Outside page; never the system by itself. -/
def searchRoute (site : WebRoute.Site) (base search words : String) : WebRoute.Route :=
  match WebRoute.searchTemplate search with
  | some template => typedRoute (WebRoute.route site base (WebRoute.expandSearch template words))
  | none => .page "search" (WebRoute.searchPageURL words)

/-- Where an address typed in the bar goes (WebRoute): a URL as a link would, a
`:command` as `foafnaut://command/argument`, words by `searchRoute` with the search engine
`search` chosen in Settings ("" for none), and `:open URL` to the system: the one typed
command that asks for it. -/
def routeAddress (site : WebRoute.Site) (base input : String) (search : String := "") : WebRoute.Route :=
  let value := input.trimAscii.toString
  if (value.toList.take 9).map Char.toLower == WebRoute.foafnautPrefix || value.toList.map Char.toLower == "about:foafnaut".toList then typedRoute (WebRoute.routeAddress site base value) else
  match submit value with
  | .page url => typedRoute (WebRoute.route site base url)
  | .command name argument => typedRoute (WebRoute.commandRoute site name argument)
  | .search words => searchRoute site base search words
  | .system url => match WebRoute.route site base url with
    | .navigate address => .system address
    | .outside address => .system address
    | other => other

/-- A typed desktop address can display a confirmation. Web addresses remain internal. -/
def nativeRouteAddress (site : WebRoute.Site) (base input search : String) : WebRoute.Route :=
  match WebRoute.nativeOutside input with
  | some url => .outside url
  | none => match routeAddress site base input search with
    | .system url => WebRoute.route {} "" url
    | r => r

#guard nativeRouteAddress {} "" "mailto:a@example.org" "" == .outside "mailto:a@example.org"
#guard nativeRouteAddress {} "" ":open mailto:a@example.org" "" == .outside "mailto:a@example.org"
#guard nativeRouteAddress {} "" ":open https://example.org" "" == .navigate "https://example.org/"

/-- The answer of the op `shellRoute` (docs/web/hub/foafnaut/link-route.mjs). -/
def routeJson : WebRoute.Route → JSON.Json
  | .page name url => .object [("route",.string "page"),("name",.string name),("url",.string url)]
  | .graph => .object [("route",.string "graph"),("url",.string WebRoute.graphURL)]
  | .navigate url => .object [("route",.string "navigate"),("url",.string url)]
  | .outside url => .object [("route",.string "outside"),("url",.string url)]
  | .system url => .object [("route",.string "system"),("url",.string url)]
  | .command name argument => .object [("route",.string "command"),("name",.string name),("argument",.string argument)]
  | .refuse url reason => .object [("route",.string "refuse"),("url",.string url),("reason",.string reason)]

/-- Built-in pages provided by the native desktop renderer. -/
def desktopPageName (url : String) : Option String :=
  let names := ["settings", "bookmarks", "history", "about", "source", "start", "newtab"]
  names.find? (fun page => url == WebRoute.pageURL {} page) <|>
    ["search", "sparql", "wasm"].find? (fun page => url.startsWith (WebRoute.pageURL {} page) &&
      (WebRoute.pageArgument page url).isSome)

#guard desktopPageName "foafnaut://about" == some "about"
#guard desktopPageName "foafnaut://search/lean+browser" == some "search"
#guard desktopPageName "foafnaut://source" == some "source"
#guard desktopPageName "https://example.test/foafnaut:settings" == none

def desktopPageFields (url : String) : List (String × JSON.Json) :=
  match desktopPageName url with
  | some name => [("page", .string name)]
  | none => if WebRoute.nativeOutside url == some url then [("page", .string "outside")] else []

def desktopStartURL : String := WebRoute.pageURL {} "start"

def desktopNewTabURL : String := WebRoute.pageURL {} "newtab"

private def demoPages : String := "https://danbri.github.io/factoidal/web/hub/foafnaut/pages/"

private def publishedDemoLink (source file : String) : String :=
  source.replace ("href=\"" ++ file ++ "\"") ("href=\"" ++ demoPages ++ file ++ "\"")

/-- The pages folder files that the new tab page links: the demo index, the portfolio (issue
https://github.com/danbri/factoidal-core/issues/1570), the showcase demos (issue
https://github.com/danbri/factoidal-core/issues/1562) and the sound and game pages. -/
def newTabDemoFiles : List String :=
  ["index.html", "particle-rex.html", "tone.html", "portfolio/index.html", "portfolio.html", "showcase-dashboard.html",
   "showcase-dataviz.html", "books-xslt4.xml", "showcase-lettering.html", "showcase-scripts.html",
   "showcase-emoji.html", "canvas-chart.html", "wordmarks.html", "spinal-tap-sparql.html"]

/-- The original desktop new-tab page, with explicit routes from its built-in address.
Relative file addresses grant no access from a built-in page. -/
def desktopNewTabSource : String :=
  let source := include_str "pages/newtab.html"
  let source := (source.replace "href=\"start.html\"" "href=\"foafnaut://start\"").replace
    "href=\"newtab.html\"" "href=\"foafnaut://newtab\""
  newTabDemoFiles.foldl publishedDemoLink source

-- Each demo link of the new tab page goes to its published address, and no relative link is left:
-- every href is a page of the browser or an address on the web. The showcase demos are pages of the
-- project site, not copies in the app (owner, 2026-12-09: "in general we shouldn't be snapshotting
-- docs from the foafnaut dev site and bundling in the app"; issue 1562).
#guard newTabDemoFiles.all fun file =>
  (desktopNewTabSource.splitOn ("href=\"" ++ demoPages ++ file ++ "\"")).length > 1 &&
  (desktopNewTabSource.splitOn ("href=\"" ++ file ++ "\"")).length == 1
#guard ((desktopNewTabSource.splitOn "href=\"").drop 1).all fun part =>
  part.startsWith "foafnaut:" || part.startsWith "https://"

/-- A new tab or the existing blank staging document takes initial address focus.
Other commits preserve focus only when the user has already typed into the field. -/
def desktopCommitFocus (url : String) (newTab addressFocused typedSince : Bool) : String :=
  focusOnCommit url (newTab || url == desktopNewTabURL) addressFocused typedSince

theorem desktopNewTab_replay :
    desktopPageName desktopNewTabURL = some "newtab" ∧
    desktopCommitFocus desktopNewTabURL false false false = "address" := by decide

#print axioms desktopNewTab_replay

#guard desktopPageName "foafnaut://sparql/q=ASK+%7B%7D" == some "sparql"
#guard desktopPageName "https://example.test/foafnaut:sparql" == none

/-- Reuse the bundled desktop and Hub start page. The browser Settings link
uses the native route. The two demo indexes use their published addresses. -/
def desktopStartSource : String :=
  let source := include_str "pages/start.html"
  ["index.html", "stress.html"].foldl publishedDemoLink
    (source.replace "href=\"settings.html\"" "href=\"foafnaut://settings\"")

/-- The default window stays on the bundled route. An explicit launch address
continues to be the Home destination for its window. -/
def desktopHomeRoute (home : String) : Option WebRoute.Route :=
  if home == desktopStartURL then some (.page "start" desktopStartURL)
  else if home.isEmpty then none else some (.navigate home)

/-- Destinations chosen by a press on trusted window chrome. -/
def desktopControlRoute (control : Option String) (home : String) : Option WebRoute.Route :=
  match control with
  | some "settings" => some (.page "settings" (WebRoute.pageURL {} "settings"))
  | some "console" => some (.page "console" (WebRoute.pageURL {} "console"))
  | some "home" => desktopHomeRoute home
  | _ => none

theorem desktopSettingsRoute_local (home : String) :
    desktopControlRoute (some "settings") home = some (.page "settings" "foafnaut://settings") ∧
    desktopPageName "foafnaut://settings" = some "settings" := by
  constructor
  · rfl
  · decide

/-- The toolbar Console always resolves to the local Console page. -/
theorem desktopConsoleRoute_local (home : String) :
    desktopControlRoute (some "console") home = some (.page "console" "foafnaut://console") := rfl

#print axioms desktopConsoleRoute_local

theorem desktopHomeRoute_only_initial (home target : String)
    (h : desktopControlRoute (some "home") home = some (.navigate target)) :
    home = target := by
  simp only [desktopControlRoute, desktopHomeRoute] at h
  split at h
  · cases h
  · split at h <;> simp_all

theorem desktopHomeRoute_start :
    desktopControlRoute (some "home") desktopStartURL = some (.page "start" desktopStartURL) := rfl

theorem desktopStart_history : desktopPageName desktopStartURL = some "start" := by decide

#print axioms desktopHomeRoute_start
#print axioms desktopStart_history

private def tlsChoiceLabel : Net.TlsSetting.Provider → String
  | .nativeRustls => "Lean HTTP/2 and HTTP/1.1, native rustls"
  | .wasmRustls => "Lean HTTP/1.1 and WebAssembly rustls"
  | .platformTls => "Lean HTTP/1.1 and platform TLS"
  | .leanTls => "TLS in Lean"
  | .leanTlsLibrary => "LeanTLS"

/-- The note under "HTTPS transport": the HTTP version is not a setting. -/
def httpVersionNote : String :=
  "HTTP/2 is used when the server agrees to it (ALPN); otherwise HTTP/1.1."

#guard tlsChoiceLabel .nativeRustls == "Lean HTTP/2 and HTTP/1.1, native rustls"
#guard tlsChoiceLabel .wasmRustls == "Lean HTTP/1.1 and WebAssembly rustls"

private def desktopTlsChoices (available : Net.TlsSetting.Availability) : String :=
  let selected := (Net.TlsSetting.selectDefault available).toOption
  let choices : List Net.TlsSetting.Provider :=
    [.nativeRustls, .wasmRustls, .platformTls, .leanTls, .leanTlsLibrary]
  String.join (choices.map fun provider =>
    let checked := if selected == some provider then " checked" else ""
    let disabled := if available.supports provider then "" else " disabled"
    s!"<label><input type=\"radio\" name=\"tls\" value=\"{provider.id}\"{checked}{disabled}> {tlsChoiceLabel provider}</label>")

/-- The read-only "Build:" line of Settings (issue 1473): the first 9 characters of the source commit
that the host reads from the app's Info.plist (`FoafnautSourceCommit`) and passes as the fact
`buildCommit`, then "-dirty" when the value ends with it. Only ASCII letters and digits are kept,
so no host value changes the markup. No fact, or none left: "Build: unknown". A state label
with a colon (owner, 2026-12-03). -/
def buildLabel (commit : Option String) : String :=
  let keep := fun (c : Char) => c.isAlphanum && c.toNat < 128
  let id := match commit with
    | some v => String.ofList ((v.toList.take 9).filter keep)
    | none => ""
  let dirty := match commit with
    | some v => if v.endsWith "-dirty" && !id.isEmpty then "-dirty" else ""
    | none => ""
  "Build: " ++ (if id.isEmpty then "unknown" else id ++ dirty)

#guard buildLabel none == "Build: unknown"
#guard buildLabel (some "") == "Build: unknown"
#guard buildLabel (some "0123456789abcdef0123456789abcdef01234567") == "Build: 012345678"
#guard buildLabel (some "0123456789abcdef0123456789abcdef01234567-dirty") == "Build: 012345678-dirty"
#guard buildLabel (some "<b>x</b>0123456789") == "Build: bxb0"

/-- The host part of a pod address, for the state line; the whole text when it has none. -/
def podHost (pod : String) : String :=
  match pod.splitOn "://" with
  | [_, rest] => ((rest.splitOn "/").headD rest)
  | _ => pod

#guard podHost "https://pod.example/bookmarks/" == "pod.example"
#guard podHost "http://192.168.1.20:3000/me/" == "192.168.1.20:3000"

/-- The bookmarks pod section of Settings (owner, 2026-12-07, verbatim: "The remote LWS pop -
there is a vague and ugly formated text field, it does not say what goes there. Could be an
endpoint for pods? url of a pod? But then username/passwd??? ... But remote bookmarks would be the
first step, do not obsess on syncing or copying until that works."). The state lines use the
`name: value` form. `pod`: the saved address ("" none); `token`: an access token is in the
Keychain; `state`: the host's last fact about the pod ("" not tried, "reachable", else the
reason it could not be reached). -/
def podSettingsHTML (pod : String) (token : Bool) (state : String) (inUse : Bool := false)
    (tokenStore : String := "keychain") (platform : String := "ios") (lastTry : String := "") : String :=
  let esc := WebRuntimeSettings.htmlEscape
  -- `inUse`: the host writes and reads bookmarks and history in the pod (the iOS and Android
  -- view host since issue https://github.com/danbri/factoidal-core/issues/1500); a host without
  -- the sync says where they are.
  let where_ := if pod.isEmpty then "Bookmarks: stored on this device"
    else if inUse then "Bookmarks: stored at " ++ esc (podHost pod)
    else "Bookmarks: stored on this device (pod " ++ esc (podHost pod) ++ " saved, not used by this build yet: " ++
      "https://github.com/danbri/factoidal-core/issues/1500)"
  let reach := if pod.isEmpty || state.isEmpty then ""
    else if state == "reachable" then "<p><strong>Pod: reachable</strong></p>"
    else "<p><strong>Pod: not reachable (" ++ esc state ++ ")</strong></p>"
  -- The time of the try that found that fact (issue 1500): an old 401 is not read as current.
  let tried := if pod.isEmpty || lastTry.isEmpty then ""
    else "<p class=\"dim\">Last sync try: " ++ esc lastTry ++ "</p>"
  -- "Sync now" (issue 1500): a read of the pod now, with no failure wait (`PodCopy.syncNow`).
  let syncNow := if pod.isEmpty || !inUse then ""
    else "<form method=\"get\" action=\"foafnaut://settings\"><input type=\"hidden\" name=\"sync\" " ++
      "value=\"now\"> <button type=\"submit\">Sync now</button></form>"
  "<h2>Bookmarks pod</h2><p><strong>" ++ where_ ++ "</strong></p>" ++ reach ++ tried ++ syncNow ++
  "<form method=\"get\" action=\"foafnaut://settings\">" ++
  "<label for=\"pod\">Bookmarks pod address</label>" ++
  "<p class=\"dim\">URL of an LWS or Solid container where bookmarks and history are stored (as " ++
  "JSON-LD under foafnaut/bookmarks/ and foafnaut/history/), for example " ++
  "https://pod.example/bookmarks/. Leave it empty to keep bookmarks on this device. Bookmarks " ++
  "saved before are not copied to the pod. http is allowed only for a pod on this network.</p>" ++
  "<input id=\"pod\" name=\"pod\" type=\"url\" maxlength=\"4096\" placeholder=\"https://pod.example/bookmarks/\" value=\"" ++
  esc pod ++ "\"> <button type=\"submit\">Save pod address</button></form>" ++
  "<p><strong>" ++ (if token then "Pod token: set" else "Pod token: not set") ++ "</strong></p>" ++
  "<form method=\"get\" action=\"foafnaut://settings\">" ++
  "<label for=\"token\">Access token (optional)</label>" ++
  "<p class=\"dim\">A bearer token for a pod that needs one. " ++
  (if tokenStore == "file" then
    (if platform == "android" then
      "It is kept in a file of the app's private storage, not in the Android Keystore " ++
      "(https://github.com/danbri/factoidal-core/issues/1500): code that runs as this app, or a backup " ++
      "of its data, can read it. "
     else
      "It is kept in a file of the browser profile directory that only this user account can read, " ++
      "not in a system keyring (https://github.com/danbri/factoidal-core/issues/1504): code that runs " ++
      "as this user, or a backup of the directory, can read it. ")
   else if platform == "macos" then "It is kept in the macOS Keychain. "
   else "It is kept in the iOS Keychain. ") ++
  "It is sent only to addresses under the pod address. A pod that lets in the app with no login " ++
  "needs none. " ++
  (if token then "The dots stand for the saved token, not its length. Type a new token to replace it. " else "") ++
  "Save an empty field to remove the token.</p>" ++
  -- `token` is only a fact ("a token is saved"): the value is in the Keychain or the token file
  -- and never reaches this function. The mask is fixed (`WebRoute.podTokenMask`, issue
  -- https://github.com/danbri/factoidal-core/issues/1555); submitted unchanged it keeps the token.
  "<input id=\"token\" name=\"token\" type=\"password\" maxlength=\"4096\" autocomplete=\"off\"" ++
  (if token then " value=\"" ++ WebRoute.podTokenMask ++ "\"" else "") ++ "> " ++
  "<button type=\"submit\">Save token</button></form>"

#guard (podSettingsHTML "" false "").contains "<strong>Bookmarks: stored on this device</strong>"
#guard (podSettingsHTML "https://pod.example/b/" false "" true "file" "android").contains "not in the Android Keystore" &&
  !(podSettingsHTML "https://pod.example/b/" false "" true).contains "Android Keystore"
#guard (podSettingsHTML "https://pod.example/b/" false "" true "file" "linux").contains "not in a system keyring" &&
  (podSettingsHTML "https://pod.example/b/" false "" true "keychain" "macos").contains "the macOS Keychain"
#guard (podSettingsHTML "https://pod.example/b/" true "reachable" true).contains "<strong>Bookmarks: stored at pod.example</strong>"
#guard (podSettingsHTML "https://pod.example/b/" true "").contains "<strong>Bookmarks: stored on this device (pod pod.example saved"
#guard (podSettingsHTML "https://pod.example/b/" true "reachable").contains "<strong>Pod token: set</strong>"
#guard (podSettingsHTML "https://pod.example/b/" false "").contains "<strong>Pod token: not set</strong>"
-- Issue 1500: the time of the last try is beside the fact, and "Sync now" is there when the pod is used.
#guard (podSettingsHTML "https://pod.example/b/" true "HTTP 401" true "file" "android" "2026-12-09 17:43 UTC").contains
  "<p class=\"dim\">Last sync try: 2026-12-09 17:43 UTC</p>"
#guard (podSettingsHTML "https://pod.example/b/" true "reachable" true).contains "name=\"sync\" value=\"now\"> <button type=\"submit\">Sync now</button>"
#guard !(podSettingsHTML "" false "" true).contains "Sync now" && !(podSettingsHTML "" false "" true "keychain" "ios" "x").contains "Last sync try"

-- Issue https://github.com/danbri/factoidal-core/issues/1555: the field holds the fixed mask
-- when a token is saved, and no value when none is.
#guard (podSettingsHTML "https://pod.example/b/" true "").contains
  ("name=\"token\" type=\"password\" maxlength=\"4096\" autocomplete=\"off\" value=\"" ++ WebRoute.podTokenMask ++ "\">")
#guard !(podSettingsHTML "https://pod.example/b/" false "").contains WebRoute.podTokenMask
#guard (podSettingsHTML "https://pod.example/b/" false "HTTP 401").contains "<strong>Pod: not reachable (HTTP 401)</strong>"
#guard (podSettingsHTML "" false "").contains "placeholder=\"https://pod.example/bookmarks/\""
#guard !(podSettingsHTML "\"><script>" false "").contains "<script>"

/-- Label of the platform trust store choice, by the platform fact the host gives ("ios",
"macos", "android", other): rustls-platform-verifier asks Apple SecTrust on iOS and macOS and the
Android system CA store through the platform verifier on Android. -/
def platformTrustLabel (platform : String) : String :=
  if platform == "ios" || platform == "macos" then "The system trust store (Apple SecTrust)"
  else if platform == "android" then "The system trust store (Android)"
  else "The system trust store"

#guard platformTrustLabel "ios" == "The system trust store (Apple SecTrust)"
#guard platformTrustLabel "macos" == "The system trust store (Apple SecTrust)"
#guard platformTrustLabel "android" == "The system trust store (Android)"
#guard platformTrustLabel "linux" == "The system trust store"

/-- The toolbar size item of Settings (issue 1609): the state label with the size drawn at device
scale `scale`, Smaller and Larger, and one link for each step (`toolbarSteps`). The links carry
the step as a number, so the command needs no scale. -/
def toolbarSettingsHTML (size scale : Nat) : String :=
  let steps := toolbarSteps scale
  let shown := toolbarShown scale size
  let smaller := (steps.reverse.find? (· < shown)).getD 100
  let larger := (steps.find? (· > shown)).getD 200
  let stepLink := fun (n : Nat) => if n == shown then s!"<a class=\"chosen\" href=\"foafnaut://toolbar-size/{n}\" aria-current=\"true\">{n}%</a>"
    else s!"<a href=\"foafnaut://toolbar-size/{n}\">{n}%</a>"
  "<p><strong>" ++ toolbarSizeLabel shown ++ "</strong> · " ++
    s!"<a href=\"foafnaut://toolbar-size/{smaller}\">Smaller</a> · <a href=\"foafnaut://toolbar-size/{larger}\">Larger</a></p>" ++
    "<p class=\"presets\">" ++ " ".intercalate (steps.map stepLink) ++ "</p>" ++
    "<p class=\"dim\">The size of the address bar, its buttons and the tab strip. The steps are whole " ++
    "pixels of this screen.</p>"

#guard (toolbarSettingsHTML 100 3).contains "<strong>Toolbar size: 100%</strong> · <a href=\"foafnaut://toolbar-size/100\">Smaller</a> · <a href=\"foafnaut://toolbar-size/133\">Larger</a>"
#guard (toolbarSettingsHTML 133 3).contains "<a class=\"chosen\" href=\"foafnaut://toolbar-size/133\" aria-current=\"true\">133%</a>"
#guard (toolbarSettingsHTML 200 2).contains "<a href=\"foafnaut://toolbar-size/150\">Smaller</a> · <a href=\"foafnaut://toolbar-size/200\">Larger</a>"
-- A size saved on a scale-3 screen shows the size drawn on a scale-2 screen.
#guard (toolbarSettingsHTML 133 2).contains "Toolbar size: 150%"

/-! ### Haptics (issue 1609)

Owner, 2026-12-09: "If the underlying platform allows for haptics, those should be an option
(again in Settings)." The engine asks; the host plays the haptic with the OS
(`UIImpactFeedbackGenerator` on iOS, `HapticFeedbackConstants.VIRTUAL_KEY` on Android). -/

/-- The haptic of a press on `control`: "press" when "Haptics: on" and the control can be pressed
now (`pressable`), else none. -/
def pressHaptic (s : Shell) (control : Option String) : Option String :=
  if s.haptics && control.any (pressable s) then some "press" else none

/-- Kind: authority.
Says: with "Haptics: off" no press asks for a haptic.
Does not say: that the OS plays the haptic, or that the device has a haptic engine. -/
theorem pressHaptic_off (s : Shell) (control : Option String) :
    pressHaptic {s with haptics := false} control = none := by
  simp [pressHaptic]

#print axioms pressHaptic_off
#guard pressHaptic {haptics := true} (some "reload") == some "press"
#guard pressHaptic {haptics := true} (some "back") == none && pressHaptic {haptics := true} none == none
#guard pressHaptic {} (some "reload") == none

/-- The state label of the haptics setting: "Haptics: on" or "Haptics: off". -/
def hapticsLabel (on : Bool) : String := if on then "Haptics: on" else "Haptics: off"

/-- The haptics item of Settings: only on a platform whose OS gives haptics ("ios", "android"). -/
def hapticsSettingsHTML (platform : String) (on : Bool) : String :=
  if platform != "ios" && platform != "android" then "" else
  "<p><strong>" ++ hapticsLabel on ++ "</strong> · <a href=\"foafnaut://haptics/" ++ (if on then "off" else "on") ++
    "\">Turn haptics " ++ (if on then "off" else "on") ++ "</a></p><p class=\"dim\">With haptics on, a press on " ++
    "a button of the toolbar gives a light tap.</p>"

#guard hapticsSettingsHTML "linux" true == ""
#guard (hapticsSettingsHTML "ios" false).contains "<strong>Haptics: off</strong> · <a href=\"foafnaut://haptics/on\">Turn haptics on</a>"

/-- Settings for the native renderer. Lean supplies the selected TLS choice and
the choices offered by the reported transport capabilities. -/
def desktopSettingsHTML (available : Net.TlsSetting.Availability) (profile : Bool)
    (theme : String) (choices : List (String × String)) (storageRootForm : Bool := false)
    (searchChoices : String := "") (encodingChoices : String := "") (runtimeChoices : String := "")
    (tlsRoots : Option String := none) (boringMode : Bool := true)
    (buildCommit : Option String := none) (pod : String := "") (podToken : Bool := false)
    (podState : String := "") (podInUse : Bool := false) (tokenStore : String := "keychain")
    (platform : String := "ios") (sound : Bool := true) (textSize : Nat := 100)
    (osTextLabel : String := "") (podLastTry : String := "") (toolbarSize : Nat := 100)
    (scale : Nat := 1) (haptics : Bool := false) : String :=
  -- The first item (owner, 2026-12-07): the state with a colon, then the change as a link.
  let boring := "<p><strong>" ++ (if boringMode then "Boring mode: on" else "Boring mode: off") ++
    "</strong> · <a href=\"foafnaut://boring-mode/" ++ (if boringMode then "off" else "on") ++ "\">Turn boring mode " ++
    (if boringMode then "off" else "on") ++ "</a></p><p class=\"dim\">Boring mode follows the common browser " ++
    "conventions: WebKit and Safari on iOS, Firefox and Tor Browser on the desktop.</p>"
  -- The second item (issue 1528; owner, 2026-12-08: "a simple SETTING for muted"): the same form.
  let soundItem := "<p><strong>" ++ (L4Factoidal.WebAudio.Sound.ofBool sound).label ++ "</strong> · <a href=\"foafnaut://sound/" ++
    (if sound then "off" else "on") ++ "\">Turn sound " ++ (if sound then "off" else "on") ++
    "</a></p><p class=\"dim\">With sound off, pages make no sound on any output.</p>"
  -- The third item (issue https://github.com/danbri/factoidal-core/issues/1568): the text size of
  -- pages, with the steps of Safari's page zoom. A pinch on a page sets that website's own size.
  let stepLink := fun (n : Nat) => if n == textSize then s!"<a class=\"chosen\" href=\"foafnaut://text-size/{n}\" aria-current=\"true\">{n}%</a>"
    else s!"<a href=\"foafnaut://text-size/{n}\">{n}%</a>"
  let textSizeItem := "<p><strong>" ++ WebSelection.textSizeLabel textSize ++ "</strong> · " ++
    "<a href=\"foafnaut://text-size/down\">Smaller</a> · <a href=\"foafnaut://text-size/up\">Larger</a></p>" ++
    "<p class=\"presets\">" ++ " ".intercalate (WebSelection.safariSteps.map stepLink) ++ "</p>" ++
    "<p class=\"dim\">Pages use this size, except a site where a pinch chose its own size. " ++
    (if osTextLabel.isEmpty then "The system text size multiplies it." else "The system text size (" ++ osTextLabel ++ ") multiplies it.") ++ "</p>"
  -- The fourth item (issue https://github.com/danbri/factoidal-core/issues/1609), after the text
  -- size: the size of the chrome, one step for each whole chrome pixel at this device scale.
  let toolbarItem := toolbarSettingsHTML toolbarSize scale ++ hapticsSettingsHTML platform haptics
  -- One-of-N choices are radio rows (`WebRuntimeSettings.radioHTML`; owner, 2026-12-07).
  let trust := match tlsRoots with
    | none => ""
    | some used =>
      WebRuntimeSettings.radioHTML "TLS trust anchors" used
        [⟨"platform", platformTrustLabel platform, "foafnaut://tls-roots/platform"⟩,
         ⟨"webpki", "The Mozilla root list in the app (webpki-roots)", "foafnaut://tls-roots/webpki"⟩] ++
      "<p class=\"dim\">A change applies when the app starts again.</p>"
  let appearance := if profile then
    WebRuntimeSettings.radioHTML "Appearance" theme
      (choices.map fun (id, label) => ⟨id, label, s!"foafnaut://theme/{id}"⟩)
    else ""
  let storage := if profile && storageRootForm then podSettingsHTML pod podToken podState podInUse tokenStore platform podLastTry else ""
  let browsingData := if profile then
    "<h2>Browsing data</h2><p><a href=\"foafnaut://bookmarks\">Bookmarks</a> · " ++
    "<a href=\"foafnaut://history\">Saved history</a></p>"
    else ""
  -- A device-width viewport and controls of at least 44 CSS px (Apple Human Interface
  -- Guidelines, hit targets) with 16 px text (Mobile Safari zooms a text control whose font is
  -- smaller). Without the viewport `meta` an iOS host in boring mode lays the page out at 980 CSS
  -- px (`WebScripts.viewportLayoutWidth`), and the pod fields were too small to tap (owner,
  -- 2026-12-08, issue https://github.com/danbri/factoidal-core/issues/1473).
  "<!doctype html><html lang=\"en\"><meta charset=\"utf-8\">" ++
  "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\"><title>Settings</title>" ++
  "<style>body{font:16px/1.5 sans-serif;margin:24px;color:#1c2938;background:white}" ++
  "input[type=url],input[type=password],input[type=text]{box-sizing:border-box;width:100%;" ++
  "min-height:44px;font-size:16px;padding:8px;margin:4px 0}" ++
  "button{min-height:44px;font-size:16px;padding:8px 16px;margin:4px 0}" ++
  "main{max-width:760px}h1,h2{line-height:1.2}label{display:block;margin:8px 0}" ++
  "fieldset{padding:16px;border:1px solid #8995a5}legend{font-weight:bold}" ++
  ".presets a{display:inline-block;padding:2px 5px}.presets .chosen{font-weight:bold}" ++
  ".box{display:inline-block;width:12px;height:12px;border:1px solid #39516b;margin-right:4px}" ++
  ".boxon{background:#39516b}" ++ WebRuntimeSettings.radioCSS ++ "</style><main>" ++
  "<h1>Settings</h1>" ++ boring ++ soundItem ++ textSizeItem ++ toolbarItem ++ appearance ++ "<h2>Connections</h2><fieldset><legend>HTTPS transport</legend>" ++
  desktopTlsChoices available ++
  "<p>" ++ httpVersionNote ++ "</p>" ++
  "<p>The Lean TLS choices require entering <code>" ++ Net.TlsSetting.confirmText ++ "</code>.</p>" ++
  "<label>Lean TLS confirmation <input type=\"text\" disabled></label></fieldset>" ++
  "<!--foafnaut:tor-note--><p>Tor is off in this build.</p>" ++ trust ++ storage ++ browsingData ++
  searchChoices ++ encodingChoices ++ runtimeChoices ++
  "<p class=\"dim\"><strong>" ++ buildLabel buildCommit ++ "</strong></p></main></html>"

#guard (desktopSettingsHTML {nativeRustls := true} true "next" []).contains "href=\"foafnaut://bookmarks\""
#guard (desktopSettingsHTML {nativeRustls := true} true "next" []).contains
  "Lean HTTP/2 and HTTP/1.1, native rustls"
#guard (desktopSettingsHTML {nativeRustls := true} true "next" []).contains httpVersionNote
-- A phone lays Settings out at the device width, with text controls of at least 44 CSS px.
#guard let html := desktopSettingsHTML {nativeRustls := true} true "next" []
  html.contains "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">" &&
    html.contains "min-height:44px;font-size:16px"
-- The iOS host's TLS trust anchors: shown only when the host gives its choice; the other is a link.
#guard let html := desktopSettingsHTML {nativeRustls := true} true "next" [] (tlsRoots := some "platform")
  html.contains "<h2 class=\"size\">TLS trust anchors: The system trust store (Apple SecTrust)</h2>" &&
  html.contains "<a href=\"foafnaut://tls-roots/webpki\" role=\"radio\" aria-checked=\"false\">" &&
  html.contains "<a class=\"chosen\" href=\"foafnaut://tls-roots/platform\" role=\"radio\" aria-checked=\"true\"><span class=\"radio radioon\">"
#guard !(desktopSettingsHTML {nativeRustls := true} true "next" []).contains "tls-roots"
#guard (desktopSettingsHTML {nativeRustls := true} true "next" [] (tlsRoots := some "platform")
  (platform := "android")).contains "TLS trust anchors: The system trust store (Android)</h2>"
#guard !((desktopSettingsHTML {nativeRustls := true} true "next" [] (tlsRoots := some "platform")
  (platform := "android")).contains "SecTrust")
#guard (desktopSettingsHTML {nativeRustls := true} true "next" [] (tlsRoots := some "platform")
  (platform := "ios")).contains "TLS trust anchors: The system trust store (Apple SecTrust)</h2>"
-- Boring mode is the first item of Settings: on by default, with its state label.
#guard let html := desktopSettingsHTML {nativeRustls := true} true "next" []
  (html.splitOn "<h1>Settings</h1><p><strong>Boring mode: on</strong>").length == 2 &&
    html.contains "href=\"foafnaut://boring-mode/off\""
#guard (desktopSettingsHTML {nativeRustls := true} true "next" [] (boringMode := false)).contains "Boring mode: off"
-- Sound is the second item: "Sound: on" by default with a link that turns it off; off says so.
#guard let html := desktopSettingsHTML {nativeRustls := true} true "next" []
  html.contains "Turn boring mode off</a></p><p class=\"dim\">Boring mode follows the common browser conventions: WebKit and Safari on iOS, Firefox and Tor Browser on the desktop.</p><p><strong>Sound: on</strong>" &&
    html.contains "href=\"foafnaut://sound/off\""
#guard let html := desktopSettingsHTML {nativeRustls := true} true "next" [] (sound := false)
  html.contains "<strong>Sound: off</strong>" && html.contains "href=\"foafnaut://sound/on\""
#guard !(desktopSettingsHTML {nativeRustls := true} false "next" []).contains "href=\"foafnaut://history\""
-- Toolbar size is the fourth item, after the text size (issue 1609).
#guard let html := desktopSettingsHTML {nativeRustls := true} true "next" [] (toolbarSize := 133) (scale := 3)
  html.contains "<strong>Toolbar size: 133%</strong>" &&
    ((html.splitOn "Text size: 100%")[1]!.splitOn "Toolbar size: 133%").length == 2
-- Text size is the third item: its state label, the two steps beside it, and Safari's steps (issue 1568).
#guard let html := desktopSettingsHTML {nativeRustls := true} true "next" [] (textSize := 125)
  html.contains "<p><strong>Text size: 125%</strong> · <a href=\"foafnaut://text-size/down\">Smaller</a>" &&
    html.contains "<a class=\"chosen\" href=\"foafnaut://text-size/125\" aria-current=\"true\">125%</a>" &&
    html.contains "<a href=\"foafnaut://text-size/300\">300%</a>" &&
    (html.splitOn "<strong>Sound: on</strong>").length == 2 &&
    ((html.splitOn "<strong>Sound: on</strong>")[1]!.splitOn "Text size: 125%").length == 2
-- The Build line is the last item of Settings and read-only (no link); no fact: unknown.
#guard let html := desktopSettingsHTML {nativeRustls := true} true "next" []
  html.endsWith "<p class=\"dim\"><strong>Build: unknown</strong></p></main></html>"
#guard let html := desktopSettingsHTML {nativeRustls := true} true "next" [] (buildCommit := some "0123456789abcdef0123456789abcdef01234567")
  html.endsWith "<strong>Build: 012345678</strong></p></main></html>" && !html.contains "href=\"foafnaut://build"

#guard (desktopSettingsHTML {} true "dark" [("dark","Dark"),("light","Light")]).contains
  "<h2 class=\"size\">Appearance: Dark</h2>"
#guard (desktopSettingsHTML {} true "dark" [("dark","Dark"),("light","Light")]).contains
  "href=\"foafnaut://theme/light\""

/-- The answer of the older op `shellSubmit`: words are the browser's search page. -/
def Go.json : Go → JSON.Json
  | .page url => .object [("go",.string "page"),("url",.string url)]
  | .system url => .object [("go",.string "system"),("url",.string url)]
  | .command name argument => .object [("go",.string "command"),("name",.string name),("argument",.string argument)]
  | .search words => .object [("go",.string "page"),("url",.string (WebRoute.searchPageURL words))]

/-! ### Theorems: words typed in the bar go to no one -/

theorem link_not_system (href u : String) : link href ≠ .system u := by
  intro h
  unfold link at h
  split at h
  · split at h
    all_goals (try simp only [command] at h)
    all_goals (try split at h)
    all_goals simp at h
  · simp at h

/-- Text in the bar that is not a `:command` never goes to the system. -/
theorem submit_not_system (input u : String) (h : (input.trimAscii.toString).startsWith ":" = false) :
    submit input ≠ .system u := by
  intro hs
  unfold submit at hs
  simp only [h, Bool.false_eq_true, if_false] at hs
  split at hs
  · exact link_not_system _ _ hs
  · split at hs
    · exact link_not_system _ _ hs
    · simp at hs

/-- A typed address reaches the system only by `:open URL`. -/
theorem routeAddress_system_only_open (site : WebRoute.Site) (base input search u : String)
    (h : routeAddress site base input search = .system u) :
    ∃ url, submit (input.trimAscii.toString) = .system url := by
  have typed : ∀ r, typedRoute r ≠ .system u := by
    intro r; cases r <;> simp [typedRoute]
  unfold routeAddress at h
  dsimp only at h
  split at h
  · exact absurd h (typed _)
  · split at h
    · exact absurd h (typed _)
    · exact absurd h (typed _)
    · rename_i words _
      unfold searchRoute at h
      split at h
      · exact absurd h (typed _)
      · simp at h
    · rename_i url hs
      exact ⟨url, hs⟩

/-- With no search engine chosen, words typed in the bar open the browser's own search
page: a `foafnaut:` address, so no request carries them anywhere. -/
theorem words_stay_local (site : WebRoute.Site) (base input search words : String)
    (hs : WebRoute.searchTemplate search = none)
    (hw : submit (input.trimAscii.toString) = .search words)
    (hp : ((((input.trimAscii.toString).toList.take 9).map Char.toLower == WebRoute.foafnautPrefix) ||
      ((input.trimAscii.toString).toList.map Char.toLower == "about:foafnaut".toList)) = false) :
    routeAddress site base input search = .page "search" (WebRoute.searchPageURL words) := by
  simp only [routeAddress, hp, Bool.false_eq_true, if_false, hw, searchRoute, hs]

/-- No setting means no search engine: words never go into an outbound address. -/
theorem no_engine_by_default (site : WebRoute.Site) (base words : String) :
    searchRoute site base "" words = .page "search" (WebRoute.searchPageURL words) := by
  simp [searchRoute, WebRoute.no_default_search]

/-- The words reach a web address only through the template of the engine chosen. -/
theorem words_only_to_chosen (site : WebRoute.Site) (base search words : String) (r : WebRoute.Route)
    (h : searchRoute site base search words = r) (hl : ∀ n u, r ≠ .page n u) :
    ∃ template, WebRoute.searchTemplate search = some template ∧
      r = typedRoute (WebRoute.route site base (WebRoute.expandSearch template words)) := by
  unfold searchRoute at h
  split at h
  · rename_i template ht; exact ⟨template, ht, h.symm⟩
  · exact absurd h.symm (hl _ _)

/-! ### View source -/

/-- Characters shown of one source: the page limit is 49152 paint items. -/
def sourceLimit : Nat := 8000

private def escapeText (value : String) : String :=
  String.join (value.toList.map fun c =>
    if c == '&' then "&amp;" else if c == '<' then "&lt;" else if c == '>' then "&gt;"
    else if c.toNat < 32 || c.toNat > 126 then "?" else c.toString)

/-- Spaces at the start of a line become padding, so indentation survives. -/
private def sourceLine (line : String) : String :=
  let chars := line.toList.map (fun c => if c == '\t' then ' ' else c)
  let indent := (chars.takeWhile (· == ' ')).length
  let body := String.ofList (chars.drop indent)
  if body.isEmpty then "<p style=\"height:16px\"></p>" else
  s!"<p style=\"padding-left:{indent*6}px\">{escapeText body}</p>"

/-- A page that shows a source as text. The kind says what the source is. -/
def sourcePage (kind url source : String) : String :=
  let shown := (source.take sourceLimit).toString
  let length := source.length
  let cut := if length > sourceLimit
    then s!"<h2>Shown: the first {sourceLimit} of {length} characters</h2>" else ""
  let name := ((url.splitOn "/").getLast?).getD url
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><title>" ++ escapeText (kind ++ ": " ++ name) ++
  "</title><style>body{font-family:sans-serif;margin:12px;font-size:12px;line-height:16px;color:#203040;background:#f4f4ee}" ++
  "h1{margin:0;padding-bottom:8px;font-size:14px;line-height:20px;color:#a0186a}h2{margin:0;padding-bottom:8px;font-size:12px;color:#a0186a}p{margin:0}</style></head><body><h1>" ++
  escapeText (kind ++ " of " ++ url) ++ "</h1>" ++ cut ++
  String.join ((shown.splitOn "\n").map sourceLine) ++ "</body></html>"

/-- View Source is prepared from the current document, in a dedicated local tab. -/
def nativeSourceView (active count : Nat) (url source : String) : Option (WebHistory.TabChange × String) :=
  (WebHistory.openTab active count true).map fun change => (change, sourcePage "Source" url source)

theorem nativeSourceView_atLimit (active count : Nat) (url source : String)
    (full : WebHistory.tabLimit ≤ count) : nativeSourceView active count url source = none := by
  simp [nativeSourceView, WebHistory.openTab_atLimit active count full]

#print axioms nativeSourceView_atLimit

#guard (nativeSourceView 0 1 "https://example.test/" "<script>bad()</script>").any fun (change, html) =>
  change == .openTab 1 && (html.splitOn "&lt;script&gt;bad()&lt;/script&gt;").length == 2
#guard desktopPageName "foafnaut://source" == some "source"

/-! ### The browser's own pages for words and for other programs

Written here, by the browser (AGENT-BRIEF: the browser's own words are Lean). -/

/-- Text for HTML: `&`, `<`, `>` and `"` escaped; controls dropped; other characters kept. -/
def htmlText (value : String) : String :=
  String.join (value.toList.map fun c =>
    if c == '&' then "&amp;" else if c == '<' then "&lt;" else if c == '>' then "&gt;" else if c == '"' then "&quot;"
    else if c.toNat < 32 || c.toNat == 127 then "" else c.toString)

def ownPageStyle : String :=
  "<style>body{margin:24px;font-family:system-ui,sans-serif;font-size:16px;line-height:24px;color:#1f2328;background:#f7f8fb}" ++
  "h1{margin:0 0 12px;font-size:22px;line-height:30px;color:#184078}h2{margin:20px 0 8px;font-size:18px;line-height:26px;color:#184078}" ++
  "p{margin:0 0 12px;max-width:640px}.url{font-family:monospace;overflow-wrap:anywhere;color:#3b4652}.dim{color:#5d666c}" ++
  ".go{display:inline-block;margin-top:8px;padding:10px 18px;border-radius:20px;background:#0b57d0;color:#ffffff;font-weight:bold;text-decoration:none}</style>"

/-- The English Wikipedia article address for the words (the Hub reads it in the tab
through the Wikimedia REST API, which allows it; the native browser reads it directly). -/
def wikipediaURL (words : String) : String := "https://en.wikipedia.org/wiki/" ++ WebRoute.encodeTitle words

/-- The page `foafnaut://search/WORDS`: what was typed, and the choices. `found` is (kind,
url, title) from the browser's own data (`WebState.searchFound` and the open tabs);
`stateOn` says whether history and bookmarks are kept in this window; `search` is the
search engine chosen in Settings. Nothing on this page is fetched to show it; each link
is a choice the person makes. -/
def searchPage (words : String) (found : List (String × String × String)) (stateOn : Bool) (search : String) : String :=
  let shown := htmlText words
  let item := fun (e : String × String × String) =>
    let (kind, url, title) := e
    s!"<p><a href=\"{htmlText url}\">{htmlText (if title.isEmpty then url else title)}</a> <span class=\"dim\">{kind}</span><br><span class=\"url\">{htmlText url}</span></p>"
  let local_ :=
    if !found.isEmpty then String.join (found.map item)
    else if stateOn then "<p>Nothing in your open tabs, bookmarks or history matches.</p>"
    else "<p>Nothing in your open tabs matches. History and bookmarks are not kept in this window.</p>"
  let engine := match WebRoute.searchTemplate search with
    | some template =>
      s!"<p><a class=\"go\" href=\"{htmlText (WebRoute.expandSearch template words)}\">Search with {htmlText (WebRoute.searchName search)}</a></p>" ++
      "<p>The search engine you chose in <a href=\"foafnaut://settings\">Settings</a> gets the words when you press the button.</p>"
    | none =>
      "<p>No search engine is chosen, so the words were sent to no one. " ++
      "<a href=\"foafnaut://settings\">Choose a search engine in Settings</a>; until you do, words typed in the address bar open this page.</p>"
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><title>" ++ shown ++ " (search)</title>" ++ ownPageStyle ++ "</head><body>" ++
  s!"<h1>You typed: {shown}</h1>" ++
  "<p>This page was made inside Foafnaut. The words have not left this browser.</p>" ++
  "<h2>In this browser</h2>" ++ local_ ++
  "<h2>Look it up</h2>" ++
  s!"<p><a class=\"go\" href=\"{htmlText (wikipediaURL words)}\">Look it up on Wikipedia</a></p>" ++
  "<p>Opens the English Wikipedia article with this title, read inside Foafnaut. Wikipedia gets the words when you press the button.</p>" ++
  "<h2>Search the web</h2>" ++ engine ++ "</body></html>"

/-- The Settings section (`<!--foafnaut:search-->`): the choice now, a button for each
engine and for none, and how to give an engine of one's own. None is chosen by default and
the list is in alphabetical order. -/
def searchChoicesHTML (setting : String) : String :=
  let chosen := WebRoute.searchSetting setting
  let current := if chosen.isEmpty then "none" else chosen
  let rows : List WebRuntimeSettings.Choice := ⟨"none", "None", "foafnaut://search-engine/none"⟩ ::
    WebRoute.searchEngines.map fun e => ⟨e.id, e.name, s!"foafnaut://search-engine/{e.id}"⟩
  -- A search engine of one's own is not a row: the heading names it, and no row is filled.
  WebRuntimeSettings.radioHTML "Search engine" current rows (some (WebRoute.searchName chosen)) ++
  "<p>Words typed in the address bar that are not an address go to no one until you choose a search engine here. " ++
  "Until then they open a page of this browser that looks in your open tabs, bookmarks and history, and offers Wikipedia. " ++
  "Once you choose one, the words you type go to it and to no one else.</p>" ++
  "<p>Your own: type :search-engine and an address with %s where the words go, for example " ++
  "<span class=\"url\">:search-engine https://example.org/search?q=%s</span></p>"

/-- The Outside page for an address that leaves the browser only by a press: a web
address the tab can not read (the Hub: the site does not allow it), Textnaut's own Hub
page, or another program's address (`mailto:`, `tel:`, `sms:`). Its one button is a link to
the same address; while this page is shown, that link is the press (`WebRoute.Site.outside`)
and the host hands the address to the system. -/
def outsidePage (url : String) (hub textnaut : Bool) : String :=
  let web := url.startsWith "http://" || url.startsWith "https://"
  let (heading, why, button) :=
    if textnaut then ("Textnaut opens in its own page",
      "<p>Textnaut has its own page on the Hub; it does not open inside this one.</p>", "Open in a new browser tab")
    else if web && hub then ("This site can not be read from inside the Hub page",
      "<p>The browser this page runs in lets a page read another site only when that site allows it (cross-origin rules, CORS), and this one does not. " ++
      "The Hub keeps copies of some openly licensed pages, but not of this one. The Foafnaut app on a computer, and Textnaut in a terminal, read it directly.</p>",
      "Open in a new browser tab")
    else if web then ("This address opens in your default browser",
      "<p>Foafnaut opens it in your default browser only if you press the button.</p>", "Open in your browser")
    else ("This link opens another program",
      "<p>This address belongs to another program (mail, phone or messages). Foafnaut opens it only if you press the button.</p>",
      if url.startsWith "mailto:" then "Open in your mail app" else if url.startsWith "tel:" then "Open in your phone app" else "Open in your messages app")
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><title>Another site</title>" ++ ownPageStyle ++ "</head><body>" ++
  s!"<h1>{heading}</h1><p class=\"url\">{htmlText url}</p>{why}" ++
  s!"<p><a class=\"go\" href=\"{htmlText url}\">{button}</a></p>" ++
  "<p>Back (the arrow, or Command-Left) returns to the page before.</p></body></html>"

#guard ((searchPage "a <b>" [] true "").splitOn "&lt;b&gt;").length == 3
#guard ((searchPage "lean browser" [] true "").splitOn "duckduckgo").length == 1
#guard ((searchPage "lean browser" [] true "").splitOn "https://en.wikipedia.org/wiki/lean_browser").length == 2
#guard ((searchChoicesHTML "").splitOn "class=\"chosen\" href=\"foafnaut://search-engine/none\"").length == 2
#guard ((searchChoicesHTML "mojeek").splitOn "class=\"chosen\"").length == 2
#guard ((outsidePage "mailto:a@example.org" false false).splitOn "Open in your mail app").length == 2

/-! ### Editing the find text -/

/-- The longest text find takes. -/
def maxFind : Nat := 256

/-- What a key or typed text in the find field asks: the text after it, and a step. -/
inductive FindStep where
  | none
  | next
  | previous
  | close
  deriving Repr, BEq, DecidableEq

def FindStep.name : FindStep → String
  | .none => "none" | .next => "next" | .previous => "previous" | .close => "close"

/-- Typed text is added at the end (line breaks and control characters dropped, at most
`maxFind` characters); Delete (key 51) removes the last grapheme; Return and Enter (36, 76)
go to the next match, with Shift the one before; Escape (53) closes find. The field has no
caret to move: other keys change nothing. -/
def findEdit (query : String) (typed : Option String) (code modifiers : Nat) : String × FindStep :=
  match typed with
  | some value => ((String.ofList ((query ++ clean value).toList.take maxFind)),.none)
  | none =>
    if code == 51 then (String.ofList (query.toList.take (graphemeBefore query query.length)),.none)
    else if code == 36 || code == 76 then (query,if has modifiers shiftBit then .previous else .next)
    else if code == 53 then (query,.close)
    else (query,.none)

#guard findEdit "ab" (some "c") 0 0 == ("abc",.none)
#guard findEdit "ab" none 51 0 == ("a",.none)
#guard findEdit "" none 51 0 == ("",.none)
#guard findEdit "ab" none 36 0 == ("ab",.next) && findEdit "ab" none 36 1 == ("ab",.previous)
#guard findEdit "ab" none 53 0 == ("ab",.close)
#guard (findEdit (String.ofList (List.replicate 300 'x')) (some "y") 0 0).1.length == maxFind

/-! ### Pending navigation

The window keeps this value per tab. Only the engine-accepted address appears
during loading. A response from a replaced or stopped transfer cannot settle a
later one. This state contains no committed history. -/

structure PendingNavigation where
  serial : Nat := 0
  url : String := ""
  failed : Bool := false
  deriving Repr, BEq

def PendingNavigation.start (pending : PendingNavigation) (url : String) : PendingNavigation :=
  {serial := pending.serial + 1, url}

/-- A start of `url` while `url` is the navigation in flight of the tab (not settled). -/
def navigationDuplicate (pending : PendingNavigation) (url : String) : Bool :=
  !pending.url.isEmpty && pending.url == url

#guard navigationDuplicate {serial := 3, url := "https://en.wikipedia.org/wiki/Map"} "https://en.wikipedia.org/wiki/Map"
#guard !navigationDuplicate {serial := 3, url := "https://en.wikipedia.org/wiki/Map"} "https://example.test/"
#guard !navigationDuplicate {serial := 3} "https://en.wikipedia.org/wiki/Map"

def PendingNavigation.active (pending : PendingNavigation) (serial : Nat) : Bool :=
  pending.serial == serial && !pending.url.isEmpty

def PendingNavigation.settle (pending : PendingNavigation) (serial : Nat)
    (failed : Bool) : PendingNavigation :=
  if pending.active serial then {pending with url := "", failed} else pending

/-- Kind: boundary. Says: a stale or inactive generation cannot alter pending
chrome. Does not say: that the host cancelled the underlying byte transfer. -/
theorem PendingNavigation.settle_inactive (pending : PendingNavigation) (serial : Nat)
    (failed : Bool) (h : pending.active serial = false) :
    pending.settle serial failed = pending := by
  simp [PendingNavigation.settle, h]

/-- Kind: boundary. Says: starting another navigation advances the generation,
so a completion for the previous generation has no effect on the new cue. -/
theorem PendingNavigation.settle_replaced (pending : PendingNavigation) (url : String)
    (failed : Bool) : (pending.start url).settle pending.serial failed = pending.start url := by
  apply PendingNavigation.settle_inactive
  have different : pending.serial + 1 ≠ pending.serial := by omega
  simp [PendingNavigation.active, PendingNavigation.start, different]

#print axioms PendingNavigation.settle_replaced

#guard let first := PendingNavigation.start {} "https://example.org/"
       let next := first.start "https://example.com/"
       (next.settle first.serial true) == next &&
         (next.settle next.serial true) == {serial := next.serial, failed := true}
#guard let openPage := PendingNavigation.start {} "https://example.org/"
       let stopped := openPage.settle openPage.serial false
       !stopped.active openPage.serial && !stopped.failed

/-! ### Find in a desktop window -/

/-- The find bar is shared by the window. A new document keeps the query and resets
its matches. The host keeps this value opaque between calls. -/
structure FindState where
  openBar : Bool := false
  focused : Bool := false
  query : String := ""
  current : Nat := 0
  count : Nat := 0
  deriving Repr, BEq

/-- Which document work this action asks for. Refresh leaves the scroll alone. -/
inductive FindEffect where
  | none
  | refresh
  | reveal
  deriving Repr, BEq

def FindEffect.name : FindEffect → String
  | .none => "none" | .refresh => "refresh" | .reveal => "reveal"

structure FindUpdate where
  state : FindState
  effect : FindEffect
  handled : Bool := true
  deriving Repr, BEq

/-- The zero-based match index. No match gives zero. -/
def findIndex (current count : Nat) : Nat :=
  if count == 0 then 0 else current % count

theorem findIndex_zero (current : Nat) : findIndex current 0 = 0 := by
  simp [findIndex]

theorem findIndex_lt (current count : Nat) (positive : 0 < count) :
    findIndex current count < count := by
  simpa [findIndex, Nat.ne_of_gt positive] using Nat.mod_lt current positive

def FindState.searching (s : FindState) : Bool :=
  s.openBar && !s.query.isEmpty

/-- The render inputs. A closed bar supplies no find input and asks for no glyph walk. -/
def FindState.render (s : FindState) : Option (String × Nat) :=
  if s.searching then some (s.query,s.current) else none

theorem FindState.render_closed (s : FindState) (closed : s.openBar = false) :
    s.render = none := by
  simp [FindState.render, FindState.searching, closed]

/-- A refresh takes the count from the laid-out document and normalises the index. -/
def FindState.found (s : FindState) (count : Nat) : FindState :=
  {s with count, current := findIndex s.current count}

def FindState.show (s : FindState) : FindUpdate :=
  ⟨{s with openBar := true, focused := true},
   if !s.openBar && !s.query.isEmpty then .reveal else .none, true⟩

def FindState.close (s : FindState) : FindUpdate :=
  ⟨{s with openBar := false, focused := false, current := 0, count := 0},.none,true⟩

def FindState.blur (s : FindState) : FindUpdate :=
  ⟨{s with focused := false},.none,false⟩

def FindState.step (s : FindState) (backward : Bool) : FindUpdate :=
  if s.query.isEmpty then s.show else
  let wanted := if backward then s.current+s.count-1 else s.current+1
  ⟨{s with openBar := true, current := findIndex wanted s.count},.reveal,true⟩

def FindState.documentChanged (s : FindState) : FindUpdate :=
  ⟨{s with current := 0, count := 0},if s.searching then .refresh else .none,false⟩

/-- A closed or unfocused field does not consume page input. Escape closes an open
bar even when it has lost focus, unless the command modifier is pressed. -/
def FindState.input (s : FindState) (typed : Option String) (code modifiers : Nat) : FindUpdate :=
  if typed.isNone && (has modifiers commandBit || has modifiers 8) then ⟨s,.none,false⟩
  else if !s.focused then
    if s.openBar && typed.isNone && code == 53 then s.close
    else ⟨s,.none,false⟩
  else
    let (query,action) := findEdit s.query typed code modifiers
    match action with
    | .next => s.step false
    | .previous => s.step true
    | .close => s.close
    | .none =>
      if query == s.query then ⟨s,.none,true⟩
      else
        ⟨{s with query, current := 0, count := 0},
         if query.isEmpty then .none else .reveal, true⟩

/-- Keep a visible match in place. A new match outside the view is put one third
of the way down it, subject to the page bounds. Rows are backing pixels. -/
def findReveal (scroll content view : Nat) (rect : Option (Nat × Nat)) : Nat :=
  let limit := content-view
  let target := match rect with
    | some (row,rows) =>
      if row < scroll || scroll+view < row+rows then row-view/3 else scroll
    | none => scroll
  min target limit

theorem findReveal_le_limit (scroll content view : Nat) (rect : Option (Nat × Nat)) :
    findReveal scroll content view rect ≤ content-view := by
  exact Nat.min_le_right _ _

theorem FindState.close_retains_query (s : FindState) :
    s.close.state.query = s.query ∧ s.close.state.render = none := by
  simp [FindState.close, FindState.render, FindState.searching]

#print axioms findIndex_zero
#print axioms findIndex_lt
#print axioms FindState.render_closed
#print axioms findReveal_le_limit
#print axioms FindState.close_retains_query

private def findExample : FindState :=
  {openBar := true, focused := true, query := "quick", current := 2, count := 3}

#guard (findExample.step false).state.current == 0
#guard ((findExample.step false).state.step true).state.current == 2
#guard findExample.documentChanged.state.query == "quick" &&
  findExample.documentChanged.state.current == 0 && findExample.documentChanged.effect == .refresh
#guard (findExample.input none 53 0).state.render.isNone
#guard ({findExample with focused := false}.input (some "x") 0 0).handled == false
#guard findReveal 0 1200 240 (some (400,16)) == 320
#guard findReveal 200 1200 240 (some (300,16)) == 200
#guard findReveal 0 300 240 (some (270,20)) == 60

/-! ### The value the host keeps -/

private def str (j : JSON.Json) (key : String) (fallback := "") : String :=
  match j.field? key with | some (.string value) => value | _ => fallback
private def nat (j : JSON.Json) (key : String) (fallback := 0) : Nat :=
  match j.field? key with | some (.number value) => value.toNat?.getD fallback | _ => fallback
private def flag (j : JSON.Json) (key : String) : Bool :=
  match j.field? key with | some (.bool value) => value | _ => false

/-- Transitions only for routes the engine already accepted. A failed address
remains visible for correction. Stopping restores the committed address. -/
def pendingNavigationAnswer (request : JSON.Json) : JSON.Json :=
  let raw := (request.field? "state").getD .null
  let pending : PendingNavigation := {serial := nat raw "serial", url := str raw "url", failed := flag raw "failed"}
  let serial := nat request "serial"
  let action := str request "action"
  -- A second activation of the address that is loading in this tab is ignored, as browsers
  -- do (issue 1473: two loads of one Wikipedia page 1 s apart both fetched everything); the
  -- host asks for this rule with `ignoreDuplicate`. Any other start supersedes the load.
  let duplicate := action == "start" && flag request "ignoreDuplicate" &&
    navigationDuplicate pending (str request "url")
  let starting := action == "start" && !(str request "url").isEmpty && !duplicate
  let settling := (["done","failed","stop"].contains action) && pending.active serial
  let next := if starting then pending.start (str request "url")
    else if settling then pending.settle serial (action == "failed") else pending
  let loading := !next.url.isEmpty
  let display := if loading then next.url
    else if settling && action == "done" then str request "url"
    else if settling && action == "failed" then pending.url
    else str request "committed"
  .object [("serial",.number (toString next.serial)),("url",.string next.url),("failed",.bool next.failed),
    ("loading",.bool loading),("applied",.bool (starting || settling)),("display",.string display),
    ("resetField",.bool (starting || (settling && !flag request "typed"))),("duplicate",.bool duplicate)]

private def loadingMap : JSON.Json :=
  .object [("serial",.number "3"),("url",.string "https://en.wikipedia.org/wiki/Map"),("failed",.bool false)]
private def startAgain (url : String) (once : Bool) : JSON.Json :=
  pendingNavigationAnswer (.object [("action",.string "start"),("url",.string url),("state",loadingMap),
    ("committed",.string "https://example.test/"),("ignoreDuplicate",.bool once)])
-- The same address again, with the host's rule: ignored; the load in flight keeps its serial.
#guard (startAgain "https://en.wikipedia.org/wiki/Map" true).field? "duplicate" == some (.bool true)
#guard (startAgain "https://en.wikipedia.org/wiki/Map" true).field? "applied" == some (.bool false)
#guard (startAgain "https://en.wikipedia.org/wiki/Map" true).field? "serial" == some (.number "3")
-- Another address supersedes it; a host without the rule starts again.
#guard (startAgain "https://example.test/b" true).field? "applied" == some (.bool true)
#guard (startAgain "https://en.wikipedia.org/wiki/Map" false).field? "applied" == some (.bool true)

/-! ### The offline page (https://github.com/danbri/factoidal-core/issues/1473)

Owner, 2026-12-07, verbatim: "Save this rex game alongside our svg animation. We will use it, as
Chrome use theirs, for when the browser is offline." The game (Particle Rex,
`tools/ios/pages/particle-rex`) is the built-in page `foafnaut://offline`. The host gives its
bytes; this section decides when a failed navigation shows it. -/

/-- The canonical address of the offline page. -/
def offlinePageURL : String := WebRoute.pageURL {} "offline"

/-- The facts that a host gives about the wire whose failure ended a navigation, before any
response: `dns` (the name did not resolve), `refused` (the connection was refused), `reset` (the
connection was closed or reset before a response), `timeout` (no response before the deadline),
`unreachable` (no route, network down), `offline` (the host knows there is no network). Other
facts (`tls`: a TLS handshake or certificate refusal; `protocol`; `other`; `""`: no wire failed,
for example a refusal by policy) are not in this list. -/
def offlineTransports : List String := ["dns", "refused", "reset", "timeout", "unreachable", "offline"]

/-- A failed navigation shows the offline page when the server could not be reached: no HTTP
response (`status` 0) and a transport fact of `offlineTransports`.
Says: an HTTP status, a TLS refusal or a refusal by policy keeps the failed-load state of before.
Does not say: that the device has no network; one server that cannot be reached is enough. -/
def navigationOffline (status : Nat) (transport : String) : Bool :=
  status == 0 && offlineTransports.contains transport

theorem navigationOffline_no_status {status : Nat} (transport : String) (h : status ≠ 0) :
    navigationOffline status transport = false := by
  simp [navigationOffline, h]

#print axioms navigationOffline_no_status

#guard offlinePageURL == "foafnaut://offline"
#guard ["dns", "refused", "reset", "timeout", "unreachable", "offline"].all (navigationOffline 0 ·)
#guard !navigationOffline 404 "" && !navigationOffline 500 "" && !navigationOffline 404 "reset"
#guard !navigationOffline 0 "tls" && !navigationOffline 0 "protocol" && !navigationOffline 0 "other"
#guard !navigationOffline 0 ""

/-- The class of a raw socket error number of the operating system family `os` (`darwin`: iOS
and macOS, `<sys/errno.h>`; `linux`: Linux and Android, `asm-generic/errno.h`), for a number
whose error kind the host could not name. Rust's standard library gives `EHOSTDOWN` as
`Uncategorized`, so the host gives `other` and the number. On 2026-12-07, on an iPhone with
Wi-Fi and cellular off, a load of w3.org showed "Load failed", not the offline page
(https://github.com/danbri/factoidal-core/issues/1473); the host's facts of that run are not
known, so each number of these tables that means "no route or no network" is in it.
Says: the class of the numbers in the tables. Does not say: that a number not in a table is not
an offline error; it is `other`. -/
def errnoTransport (os : String) (errno : Nat) : String :=
  let table : List (Nat × String) :=
    if os == "darwin" then
      [(32, "reset"), (49, "unreachable"), (50, "unreachable"), (51, "unreachable"),
       (52, "reset"), (53, "reset"), (54, "reset"), (57, "reset"), (60, "timeout"),
       (61, "refused"), (64, "unreachable"), (65, "unreachable")]
    else if os == "linux" then
      [(32, "reset"), (99, "unreachable"), (100, "unreachable"), (101, "unreachable"),
       (102, "reset"), (103, "reset"), (104, "reset"), (107, "reset"), (110, "timeout"),
       (111, "refused"), (112, "unreachable"), (113, "unreachable")]
    else []
  (table.lookup errno).getD "other"

/-- The class of a failed wire: the host's named fact when it names one of `offlineTransports`
or `tls`/`protocol`, else the class of the raw number (`errnoTransport`). -/
def navigationTransport (transport os : String) (errno : Nat) : String :=
  if transport == "other" && errno != 0 then errnoTransport os errno else transport

#guard navigationTransport "other" "darwin" 64 == "unreachable"   -- EHOSTDOWN
#guard navigationTransport "other" "darwin" 51 == "unreachable"   -- ENETUNREACH
#guard navigationTransport "other" "darwin" 50 == "unreachable"   -- ENETDOWN
#guard navigationTransport "other" "darwin" 65 == "unreachable"   -- EHOSTUNREACH
#guard navigationTransport "other" "darwin" 57 == "reset"         -- ENOTCONN
#guard navigationTransport "other" "darwin" 61 == "refused"       -- ECONNREFUSED
#guard navigationTransport "other" "darwin" 60 == "timeout"       -- ETIMEDOUT
#guard navigationTransport "other" "linux" 112 == "unreachable"   -- EHOSTDOWN
#guard navigationTransport "other" "linux" 101 == "unreachable"   -- ENETUNREACH
#guard navigationTransport "other" "linux" 100 == "unreachable"   -- ENETDOWN
#guard navigationTransport "other" "darwin" 2 == "other"          -- ENOENT
#guard navigationTransport "other" "" 64 == "other"
#guard navigationTransport "other" "darwin" 0 == "other"
#guard navigationTransport "tls" "darwin" 64 == "tls"
#guard navigationTransport "dns" "darwin" 0 == "dns"

/-- Op `navigationFailure`: the host's facts about a navigation that failed (`status`: the HTTP
status of a response, 0 for none; `transport`: the fact of `offlineTransports` or another;
`errno` and `os`: the raw error number of the failed wire and its family, 0 and "" for none;
`why`: the reason, for the record only). Answers `offline`, the class (`transport`) that decided
it, and, when offline, the built-in page to show (`page` "offline", `url` `offlinePageURL`). The
address field keeps the failed URL (`display` of `pendingNavigationAnswer`), and the history
entry is the failed URL. -/
def navigationFailureAnswer (request : JSON.Json) : JSON.Json :=
  let transport := navigationTransport (str request "transport") (str request "os") (nat request "errno")
  if navigationOffline (nat request "status") transport then
    .object [("offline", .bool true), ("transport", .string transport), ("page", .string "offline"),
      ("url", .string offlinePageURL)]
  else .object [("offline", .bool false), ("transport", .string transport)]

#guard navigationFailureAnswer (.object [("status", .number "0"), ("transport", .string "dns")]) ==
  .object [("offline", .bool true), ("transport", .string "dns"), ("page", .string "offline"),
    ("url", .string "foafnaut://offline")]
#guard navigationFailureAnswer (.object [("status", .number "404"), ("transport", .string "")]) ==
  .object [("offline", .bool false), ("transport", .string "")]
#guard navigationFailureAnswer (.object [("transport", .string "tls")]) ==
  .object [("offline", .bool false), ("transport", .string "tls")]
-- EHOSTDOWN on an iPhone: kind `other`, number 64: offline.
#guard (navigationFailureAnswer (.object [("status", .number "0"), ("transport", .string "other"),
  ("errno", .number "64"), ("os", .string "darwin")])) ==
  .object [("offline", .bool true), ("transport", .string "unreachable"), ("page", .string "offline"),
    ("url", .string "foafnaut://offline")]

def FindState.ofJson (j : JSON.Json) : FindState :=
  let openBar := flag j "open"
  let count := if openBar then nat j "count" else 0
  {openBar, focused := openBar && flag j "focused",
   query := String.ofList ((str j "query").toList.take maxFind),
   current := findIndex (nat j "current") count, count}

def FindState.json (s : FindState) : JSON.Json :=
  let number := fun (n : Nat) => JSON.Json.number (toString n)
  .object [("open",.bool s.openBar),("focused",.bool s.focused),("query",.string s.query),
    ("current",number s.current),("count",number s.count)]

def FindUpdate.json (u : FindUpdate) : JSON.Json :=
  let s := u.state
  let number := fun (n : Nat) => JSON.Json.number (toString n)
  let shell := if s.openBar then
      JSON.Json.object [("findOpen",.bool true),("findFocused",.bool s.focused),
        ("find",.string s.query),("findCount",number s.count),
        ("findCurrent",number (if s.count == 0 then 0 else s.current+1))]
    else .object []
  let render := match s.render with
    | some (query,current) => JSON.Json.object [("query",.string query),("current",number current)]
    | none => .null
  .object [("state",s.json),("shell",shell),("render",render),
    ("effect",.string u.effect.name),("handled",.bool u.handled)]

/-- The window keeps the answer and sends the state back with its next action. -/
def findWindow (request : JSON.Json) : Except String JSON.Json := do
  let state := FindState.ofJson ((request.field? "state").getD .null)
  let answer ← match str request "action" with
    | "open" => pure state.show
    | "blur" => pure state.blur
    | "next" => pure (state.step false)
    | "previous" => pure (state.step true)
    | "documentChanged" => pure state.documentChanged
    | "found" => pure ⟨state.found (nat request "count"),.none,false⟩
    | "input" =>
      let text := match request.field? "text" with
        | some (.string value) => some value
        | _ => none
      pure (state.input text (nat request "key") (nat request "modifiers"))
    | _ => throw "unknown find action"
  return answer.json

#guard match findWindow (.object [("action",.string "open")]) with
  | .ok reply => (reply.field? "state").any fun state => flag state "open" && flag state "focused"
  | .error _ => false
#guard match findWindow (.object [("action",.string "input"),("state",findExample.json),
  ("key",.number "36"),("modifiers",.number "8")]) with
  | .ok reply => !flag reply "handled"
  | .error _ => false
#guard (findWindow (.object [("action",.string "unknown")])).isOk == false

/-- The icon of a tab in the JSON of the shell: `WebDocument.iconPrepare`'s answer. -/
private def tabIcon (item : JSON.Json) : Option TabIcon :=
  match item.field? "icon" with
  | some i@(.object _) =>
    let kind := str i "kind"
    let data := if kind == "svg" then str i "source" else str i "rgba"
    some ⟨kind,nat i "width",nat i "height",data⟩
  | _ => none

def Shell.ofJson (j : JSON.Json) : Shell :=
  let tabs : Array Tab := match j.field? "tabs" with
    | some (.array items) => (items.map (fun item => ({title := str item "title",icon := tabIcon item} : Tab))).toArray
    | _ => #[{}]
  let tabs := if tabs.isEmpty then #[{}] else tabs
  let address := str j "address"
  let cursor := min (nat j "cursor") address.length
  let step := fun (key : String) => match j.field? key with
    | some v@(.object _) => some (⟨str v "address",nat v "cursor",nat v "anchor"⟩ : Snapshot)
    | _ => none
  { tabs,active := min (nat j "active") (tabs.size-1),address,cursor,
    -- No anchor is no selection.
    anchor := min (nat j "anchor" cursor) address.length,undo := step "undo",redo := step "redo",typing := flag j "typing",
    focused := flag j "focused",canBack := flag j "canBack",canForward := flag j "canForward",
    loading := flag j "loading",loadFailed := flag j "loadFailed",nativeConsole := flag j "nativeConsole",
    scale := max 1 (nat j "scale" 1),theme := str j "theme" "next",pages := nat j "pages",script := str j "script" "",
    dark := flag j "dark", bookmarks := flag j "bookmarks", bookmarked := flag j "bookmarked",
    platform := str j "platform", boringMode := j.field? "boringMode" != some (.bool false),
    toolbarSize := toolbarSizeSetting (nat j "toolbarSize" 100), haptics := flag j "haptics",
    scroll := nat j "scroll", pressed := str j "pressed",
    collapse := min 100 (nat j "collapse"), collapsible := flag j "collapsible",
    swipe := match j.field? "swipe" with
      | some (.number value) => max (-100) (min 100 (value.toInt?.getD 0)) | _ => 0,
    menu := flag j "menu",
    context := (match str j "context" with | "link" => "link" | "page" => "page" | _ => ""),
    contextLink := str j "contextLink", contextSelection := flag j "contextSelection",
    popup := flag j "popup", popupX := nat j "popupX", popupY := nat j "popupY",
    popupBoring := j.field? "popupBoring" != some (.bool false), popupTabs := flag j "popupTabs",
    popupField := (match str j "popupField" with | "edit" => "edit" | "address" => "address" | "page" => "page" | _ => ""),
    loadKnown := (j.field? "loadProgress").isSome,
    loadMs := ((j.field? "loadProgress").map (nat · "elapsedMs")).getD 0,
    loadDocument := ((j.field? "loadProgress").map (flag · "document")).getD false,
    loadDone := ((j.field? "loadProgress").map (nat · "done")).getD 0,
    linkPress := (match j.field? "linkPress" with
      | some (.array [.number x,.number y,.number w,.number h]) =>
        match x.toNat?, y.toNat?, w.toNat?, h.toNat? with
        | some x, some y, some w, some h => some (x,y,w,h)
        | _, _, _, _ => none
      | _ => none),
    findOpen := flag j "findOpen",find := String.ofList ((str j "find").toList.take maxFind),findFocused := flag j "findFocused",
    findCount := nat j "findCount",findCurrent := nat j "findCurrent" }

private def Snapshot.json (v : Snapshot) : JSON.Json :=
  .object [("address",.string v.address),("cursor",.number (toString v.cursor)),("anchor",.number (toString v.anchor))]

/-- The edit state the host keeps and sends back in `shell`. -/
def Shell.editJson (s : Shell) : JSON.Json :=
  .object [("address",.string s.address),("cursor",.number (toString s.cursor)),("anchor",.number (toString s.anchor)),
    ("undo",(s.undo.map Snapshot.json).getD .null),("redo",(s.redo.map Snapshot.json).getD .null),("typing",.bool s.typing),
    ("menu",.bool s.menu),("context",.string s.context),("contextLink",.string s.contextLink),
    ("contextSelection",.bool s.contextSelection),("popup",.bool s.popup),
    ("popupX",.number (toString s.popupX)),("popupY",.number (toString s.popupY)),("popupBoring",.bool s.popupBoring),
    ("popupTabs",.bool s.popupTabs),("popupField",.string s.popupField)]

#guard submit "http://example.org/" == .page "http://example.org/"
#guard submit "example.org" == .page "https://example.org"
#guard submit "github.com/danbri" == .page "https://github.com/danbri"
#guard submit "lean browser" == .search "lean browser"
#guard (submit "lean browser").json.toString == "{\"go\":\"page\",\"url\":\"foafnaut://search/lean+browser\"}"
#guard submit ":zoom 150" == .command "zoom" "150"
#guard submit ":source" == .command "source" ""
#guard submit ":sparql SELECT ?s WHERE { ?s a <x:y> }" == .command "sparql" "q=SELECT+%3Fs+WHERE+%7B+%3Fs+a+%3Cx%3Ay%3E+%7D"
#guard link "foafnaut://sparql/q=ASK+%7B%7D" == .command "sparql" "q=ASK+%7B%7D"
#guard (sourcePage "Source" "file:///a.html" "<p>\n  x</p>").contains '&'
#guard ((sourcePage "Source" "a" (String.ofList (List.replicate 8001 'x'))).splitOn "first 8000").length == 2
#guard submit ":open https://x.org" == .system "https://x.org"
#guard link "https://github.com/danbri/factoidal-core" == .page "https://github.com/danbri/factoidal-core"
#guard link "foafnaut://theme/arcade" == .command "theme" "arcade"
#guard link "status.html" == .page "status.html"
-- The graph is a page: a link or `:graph` loads it in the tab and pushes it on the history.
#guard link "foafnaut://graph" == .page graphURL && submit ":graph" == .page graphURL
#guard link "foafnaut://settings" == .command "settings" ""
-- The address bar routes as a link does (WebRoute).
private def hubSite : WebRoute.Site := {origin := "https://x.org",pages := "https://x.org/p/"}
#guard routeAddress hubSite "https://x.org/p/index.html" ":graph" == .graph
#guard routeAddress hubSite "https://x.org/p/index.html" "foafnaut://graph" == .graph
#guard routeAddress hubSite "https://x.org/p/index.html" ":settings" == .page "settings" "https://x.org/p/settings.html"
#guard routeAddress hubSite "https://x.org/p/index.html" ":zoom 150" == .command "zoom" "150"
#guard routeAddress hubSite "https://x.org/p/index.html" "x.org/p/a.html" == .navigate "https://x.org/p/a.html"
-- Words: the browser's own search page, with no search engine chosen; the chosen one's address otherwise.
#guard routeAddress hubSite "https://x.org/p/index.html" "lean browser" == .page "search" "foafnaut://search/lean+browser"
#guard routeAddress hubSite "https://x.org/p/index.html" "lean browser" "none" == .page "search" "foafnaut://search/lean+browser"
#guard routeAddress hubSite "https://x.org/p/index.html" "lean browser" "mojeek" == .outside "https://www.mojeek.com/search?q=lean+browser"
#guard routeAddress {} "file:///p/index.html" "lean browser" "mojeek" == .navigate "https://www.mojeek.com/search?q=lean+browser"
#guard routeAddress {} "file:///p/index.html" "lean browser" "https://example.org/s?q=%s" == .navigate "https://example.org/s?q=lean+browser"
#guard routeAddress {hubSite with outside := "https://www.mojeek.com/search?q=a"} "https://www.mojeek.com/search?q=a" "a" "mojeek" == .outside "https://www.mojeek.com/search?q=a"
-- Hosts the old list sent out: the tab (native) or the Outside page (Hub).
#guard routeAddress {} "file:///p/index.html" "github.com/danbri" == .navigate "https://github.com/danbri"
#guard routeAddress hubSite "https://x.org/p/index.html" "github.com/danbri" == .outside "https://github.com/danbri"
#guard routeAddress hubSite "https://x.org/p/index.html" ":search-engine mojeek" == .command "search-engine" "mojeek"
#guard routeAddress hubSite "https://x.org/p/index.html" ":open https://x.org/a" == .system "https://x.org/a"
#guard routeAddress hubSite "https://x.org/p/index.html" ":open foafnaut:graph" == .graph
-- A struct literal sets the anchor too: `anchor := 0` would select from the start.
#guard (({address := "ac",cursor := 1,anchor := 1} : Shell).typed "b").address == "abc"
#guard (({address := "abc",cursor := 3,anchor := 3} : Shell).key 51).address == "ab"
-- The space bar (issue 1473): a typed space goes into the address.
#guard (({address := "ab",cursor := 1,anchor := 1} : Shell).typed " ").address == "a b"
-- UITextInput (issue 1473): the selection by index, clamped; a replacement of a range.
#guard (({address := "abc",cursor := 3,anchor := 3} : Shell).select 1 2).selected == "b"
#guard (({address := "abc",cursor := 3,anchor := 3} : Shell).select 9 0).anchor == 3
#guard (({address := "a😀b",cursor := 0,anchor := 0} : Shell).select 1 2).selected == "😀"
#guard (({address := "abc",cursor := 0,anchor := 0} : Shell).replaceAt 2 1 "x y").address == "ax yc"
#guard (({address := "abc",cursor := 0,anchor := 0} : Shell).replaceAt 1 2 "").address == "ac"
#guard (({address := "abc",cursor := 0,anchor := 0} : Shell).replaceAt 1 2 "x").cursor == 2
-- A typed address with a scheme and spaces (issue 1473): the WHATWG URL parser encodes a space
-- in the path and in the query as %20. Words with no scheme go to the search page.
#guard routeAddress {} "file:///p/index.html" "https://example.org/a b?q=c d" == .navigate "https://example.org/a%20b?q=c%20d"
#guard routeAddress {} "file:///p/index.html" "  https://example.org/a b  " == .navigate "https://example.org/a%20b"
#guard routeAddress {} "file:///p/index.html" "lean browser engine" == .page "search" "foafnaut://search/lean+browser+engine"
#guard routeAddress {} "file:///p/index.html" "example.org/a b" == .page "search" "foafnaut://search/example.org%2Fa+b"
#guard (({address := "abc",cursor := 0} : Shell).key 123).cursor == 0
#guard pointer {} none true == .hand && pointer {} none false == .arrow
#guard pointer {} (hit {} 1000 10 40) false == .arrow && pointer {canBack := true} (hit {} 1000 10 40) false == .hand
#guard pointer {} (some "address") true == .text && pointer {} (some "chrome") true == .arrow
#guard pointer {} (some "settings") false == .hand && pointer {tabs := #[{},{}]} (hit {tabs := #[{},{}]} 1000 40 12) false == .hand
#guard hit {nativeConsole := true} 480 398 12 == some "console" && hit {} 480 398 12 != some "console"
-- Address editing (issue 1268): a new window or tab selects the whole address, and typing replaces it.
private def opened : Shell := (({} : Shell).edit "focus" "https://example.org/a").1
#guard opened.selected == "https://example.org/a" && opened.focused
#guard (opened.typed "w").address == "w" && (opened.typed "w").cursor == 1
#guard (opened.key 51).address == "" && ((opened.key 51).edit "undo").1.address == "https://example.org/a"
-- Selected address text (issue 1268): white letters on the selection blue, and no caret.
-- With the caret only, no paint has the selection colour.
private def sameColor (a b : Rendering.Color) : Bool := a.r == b.r && a.g == b.g && a.b == b.b
private def paintsOf (c : Rendering.Color) (nodes : List Rendering.Node) : Nat :=
  nodes.foldl (fun n node => match node with
    | .paint p => match p.primitive.style.fill with
      | .solid k => if sameColor k c then n+1 else n
      | _ => n
    | _ => n) 0
private def caretOnly : Shell := {opened with anchor := opened.cursor}
#guard paintsOf selectionBackground (nodes opened 1000) == 1 && paintsOf selectionBackground (nodes caretOnly 1000) == 0
-- The letters of the selected address are drawn in the selection text colour: more white
-- paints than with the same address unselected, and the same number of paints of text in all.
#guard paintsOf selectionText (nodes opened 1000) > paintsOf selectionText (nodes caretOnly 1000)
#guard paintsOf selectionBackground (nodes {opened with theme := "arcade"} 1000) == 0
-- Command-A, Command-C, Command-X, Command-V, Command-Z and Shift-Command-Z.
private def typedAb : Shell := ((({} : Shell).edit "focus" "").1.typed "a").typed "b"
#guard typedAb.address == "ab" && (typedAb.edit "copy").2 == none
#guard ((typedAb.edit "selectAll").1.edit "copy").2 == some "ab"
#guard ((typedAb.edit "selectAll").1.edit "cut").2 == some "ab" && ((typedAb.edit "selectAll").1.edit "cut").1.address == ""
#guard ((((typedAb.edit "selectAll").1.edit "cut").1.edit "undo").1).address == "ab"
#guard ((((((typedAb.edit "selectAll").1.edit "cut").1.edit "undo").1.edit "redo").1)).address == ""
#guard ((typedAb.key 123).edit "paste" "X\n  y").1.address == "aXyb"
#guard (((typedAb.key 123).edit "paste" "X").1.edit "undo").1.address == "ab"
-- Typing is one undo step; `undo` with no step changes nothing.
#guard (typedAb.edit "undo").1.address == "" && ((typedAb.edit "undo").1.edit "undo").1.address == ""
-- A space typed alone stays: a search has spaces.
#guard (typedAb.typed " ").address == "ab "
-- Shift extends the selection; left with a selection goes to its start.
#guard ((typedAb.key 123 shiftBit).key 123 shiftBit).selected == "ab"
#guard (((typedAb.key 123 shiftBit).key 123 shiftBit).key 123).cursor == 0
#guard ((typedAb.key 115 shiftBit).typed "z").address == "z"
-- Option moves and deletes by word; Command goes to the end of the line.
private def deep : Shell := (({} : Shell).edit "focus" "http://x.org/one/two").1.key 124
#guard wordStart "http://x.org/one/two" 20 == 17 && wordEnd "http://x.org/one/two" 0 == 4
#guard (deep.key 123 optionBit).cursor == 17 && (deep.key 51 optionBit).address == "http://x.org/one/"
#guard (deep.key 123 commandBit).cursor == 0 && ((deep.key 123 commandBit).key 124 (commandBit+shiftBit)).selected == "http://x.org/one/two"
#guard (Shell.ofJson (opened.editJson)).anchor == 0 && (Shell.ofJson (((opened.typed "x").edit "undo").1.editJson)).redo.isSome
#guard (Shell.ofJson (JSON.Json.object [("address",.string "abc"),("cursor",.number "2")])).lo == 2
#guard hit {} 1000 10 1000 == none
#guard hit {} 1000 10 40 == some "back"
#guard hit {} 300 10 10 == some "back"
#guard hit {tabs := #[{},{}]} 1000 40 12 == some "tab:0"
#guard height {} 1000 > height {} 300
#guard pressBox {} 1000 "back" == none
#guard pressBox {canBack := true} 1000 "back" == some (4,30,28,28)
#guard pressBox {} 1000 "reload" == some (64,30,28,28)
#guard pressBox {} 1000 "address" == none
-- A pressed button draws other paint than a raised one; another name changes nothing.
#guard reprStr (nodes {pressed := "reload"} 1000) != reprStr (nodes {} 1000)
#guard reprStr (nodes {pressed := "address"} 1000) == reprStr (nodes {} 1000)
#guard reprStr (nodes {pressed := "back"} 1000) == reprStr (nodes {} 1000)
#guard (Shell.ofJson (.object [("pressed",.string "home")])).pressed == "home"
-- The folding chrome (owner, 2026-11-08): classic at 0, the strip at 100, a tap on it unfolds.
#guard height {} 400 == fullHeight {} 400 && height {collapse := 100} 400 == stripHeight {}
#guard height {collapse := 50} 400 < height {} 400 && height {collapse := 50} 400 > height {collapse := 100} 400
#guard hit {collapse := 100} 400 10 5 == some "expand" && hit {collapse := 100} 400 10 (stripHeight {}) == none
#guard reprStr (nodes {collapse := 0} 1000) == reprStr (nodes {} 1000)
#guard reprStr (nodes {collapse := 40,address := "https://x.org/a"} 1000) != reprStr (nodes {address := "https://x.org/a"} 1000)
#guard domainOf "https://danbri.github.io/factoidal/web/hub/" == "danbri.github.io" && domainOf "foafnaut://graph" == "foafnaut://graph"
#guard domainOf "http://u@x.org:8080?q#f" == "x.org:8080"
#guard (Shell.ofJson (.object [("collapse",.number "250"),("collapsible",.bool true)])).collapse == 100
-- A swipe's hint (WebGesture): kept from the host's shell, drawn only while it is not 0.
#guard (Shell.ofJson (.object [("swipe",.number "-60")])).swipe == -60 && (Shell.ofJson (.object [("swipe",.number "900")])).swipe == 100
#guard (nodes {swipe := -60} 800).length > (nodes {} 800).length && (nodes {swipe := 0} 800).length == (nodes {} 800).length
-- The address menu: a finger's tap, a long press or a right click on the bar opens it; a click does not.
#guard opensMenu (some "address") "tap" true && opensMenu (some "address") "hold" false && opensMenu (some "address") "context" false
#guard !opensMenu (some "address") "tap" false && !opensMenu (some "reload") "hold" true && !opensMenu none "context" true
private def menuOpen : Shell := (opened.edit "menu").1
#guard menuOpen.menu && !(({} : Shell).edit "menu").1.menu
-- A phone, 390 CSS px at 3x: both buttons in the navigation row, right of a shorter bar.
private def phone : Shell := {menuOpen with scale := 3}
#guard hit phone 1170 1100 60 == some "pasteGo" && hit phone 1170 700 60 == some "copyAddress"
#guard hit phone 1170 60 60 == some "address" && hit {phone with menu := false} 1170 1100 60 == some "settings"
#guard (menuActions phone 1170).map (·.action) == ["copy","paste"]
#guard (menuActions phone 1170).head?.bind (·.text) == some "https://example.org/a"
#guard (menuActions phone 1170).all fun a => a.rect.1+a.rect.2.2.1 ≤ 390 && a.rect.2.1+a.rect.2.2.2 ≤ fullHeight phone 1170/3
#guard menuActions {phone with menu := false} 1170 == [] && menuActions {phone with collapse := 50} 1170 == []
-- A desktop window keeps back, forward, reload and home; the menu replaces source and settings.
#guard hit menuOpen 1000 10 40 == some "back" && (menuActions menuOpen 1000).length == 2
#guard reprStr (nodes menuOpen 1000) != reprStr (nodes opened 1000)
-- Typing, a key and any other edit close the menu; Paste and go answers the cleaned address.
#guard !(menuOpen.typed "x").menu && !(menuOpen.key 123).menu && !(menuOpen.edit "selectAll").1.menu
#guard (menuOpen.edit "pasteGo" "  example.org/b\n").2 == some "example.org/b" && (menuOpen.edit "pasteGo" "\n").2 == none
#guard (Shell.ofJson menuOpen.editJson).menu && pressable menuOpen "pasteGo" && !pressable opened "pasteGo"
-- The context menu (issue 1031): a link menu, a page menu; any edit closes it; JSON keeps it.
private def linkMenu : Shell := ({} : Shell).openContext (some "https://x.org/l") false
private def pageMenu : Shell := ({canForward := true} : Shell).openContext none true
#guard (menuActions linkMenu 1000).map (·.action) == ["openTab","copy"]
#guard (menuActions linkMenu 1000).all (·.text == some "https://x.org/l")
-- Back is shown but asks nothing with no page before; Forward, Reload, View source and Copy act.
#guard (menuActions pageMenu 1000).map (·.action) == ["forward","reload","viewSource","copySelection"]
#guard ((boxes pageMenu 1000).filter (fun b => menuItemNames.contains b.name)).length == 5
#guard (menuActions linkMenu 1000).all fun a => a.rect.1+a.rect.2.2.1 ≤ 1000
#guard (Shell.ofJson linkMenu.editJson).context == "link" && (Shell.ofJson pageMenu.editJson).contextSelection
#guard (linkMenu.edit "closeMenu").1.context == "" && (linkMenu.typed "x").context == "" && (linkMenu.key 123).context == ""
#guard menuActions (menuOpen.openContext none false) 1000 |>.all (·.control != "copyAddress")
#guard reprStr (nodes linkMenu 1000) != reprStr (nodes {} 1000)

-- The flat look (2026-11-16) is the default; "classic" keeps the NeXT bevels. The system's dark
-- mode turns the default dark; an explicit "light" or "dark" setting wins over it.
#guard reprStr (nodes {dark := true} 1000) != reprStr (nodes {} 1000)
#guard reprStr (nodes {theme := "dark"} 1000) == reprStr (nodes {dark := true} 1000)
#guard reprStr (nodes {theme := "light",dark := true} 1000) == reprStr (nodes {} 1000)
#guard reprStr (nodes {theme := "classic"} 1000) != reprStr (nodes {} 1000)
#guard (Shell.ofJson (.object [("dark",.bool true)])).dark && !(Shell.ofJson (.object [])).dark
-- Loading draws the accent bar in the flat look too, and a pressed control a circle.
#guard reprStr (nodes {loading := true} 1000) != reprStr (nodes {} 1000)
#guard reprStr (nodes {pressed := "settings"} 1000) != reprStr (nodes {} 1000)

-- A press in the field of a monospace address goes to the nearest cell; with the shaped
-- word, to the nearest caret place by the shaped advances (issue 1473).
private def placeShell : Shell := {address := "abcdef", cursor := 6, anchor := 6, focused := true}
#guard (placeShell.placeAt {} 1200 0).cursor == 0
#guard (placeShell.placeAt {} 1200 100000).cursor == 6
#guard ({placeShell with address := wideText, cursor := 3, anchor := 3}.placeAt wideFont 1200 0).cursor == 0
#guard ({placeShell with address := wideText, cursor := 3, anchor := 0}.placeAt wideFont 1200 0 true).anchor == 0

/-- Kind: cost theorem. Says: the look (theme and the system's dark mode) changes no chrome
height, so a theme change or a switch to dark lays nothing out again. -/
theorem fullHeight_look (s : Shell) (theme : String) (dark : Bool) (width : Nat) :
    fullHeight {s with theme,dark} width = fullHeight s width := rfl

theorem height_look (s : Shell) (theme : String) (dark : Bool) (width : Nat) :
    height {s with theme,dark} width = height s width := rfl

/-- Kind: behaviour theorem. Says: the look changes no hit test: a press lands on the same
control in every theme, light or dark. -/
theorem hit_look (s : Shell) (theme : String) (dark : Bool) (width x y : Nat) :
    hit {s with theme,dark} width x y = hit s width x y := rfl

-- The bookmark star (issue 1473): only with a store, left of the address field; filled when
-- the page is bookmarked; a press on it keeps the page or removes the bookmark.
private def starred : Shell := {scale := 3, bookmarks := true}
#guard hit {scale := 3} 1170 250 60 == some "address" && hit {scale := 3} 1170 150 60 == some "reload"
#guard hit starred 1170 230 60 == some "bookmark" && hit starred 1170 300 60 == some "address"
#guard pressable starred "bookmark" && !pressable {} "bookmark"
#guard bookmarkAction starred == "bookmark" && bookmarkAction {starred with bookmarked := true} == "unbookmark"
#guard starShape starred "bookmark" == "star" && starShape {starred with bookmarked := true} "bookmark" == "starFilled"
#guard starShape starred "reload" == "reload"
#guard controlLabel starred "bookmark" == "Bookmark this page" &&
  controlLabel {starred with bookmarked := true} "bookmark" == "Remove bookmark"
#guard reprStr (nodes starred 1170) != reprStr (nodes {scale := 3} 1170)
#guard reprStr (nodes {starred with bookmarked := true} 1170) != reprStr (nodes starred 1170)
#guard reprStr (nodes {starred with theme := "classic", bookmarked := true} 1170) !=
  reprStr (nodes {starred with theme := "classic"} 1170)
#guard (Shell.ofJson (.object [("bookmarks",.bool true),("bookmarked",.bool true)])).bookmarked &&
  !(Shell.ofJson (.object [])).bookmarks
-- The open address menu of a phone takes the row: the star is not drawn under it.
#guard ((boxes {starred with menu := true, focused := true} 1170).filter (·.name == "bookmark")).isEmpty
#guard tabsControlOpensList "ios" && !tabsControlOpensList "mac"


/-! Touch menu checks (issue 1473): an iPhone window of 1170 × 2532 pixels at scale 3. -/
private def touchPress : Shell := ({scale := 3} : Shell).openPopup "https://example.test/a" true 1170 2532 600 1200
#guard popupShown touchPress && !menuShown touchPress
#guard (popupItems.map (popupLabel true)) == ["Open","Open in New Tab","Copy Link","Share..."]
#guard (popupItems.map (popupLabel false)) == ["Open link","Open link in new tab","Copy link address","Share link"]
-- Each row's centre hits its item; the title hits the title; the chrome and the page around
-- the menu hit "popupOutside".
#guard (popupBoxes touchPress 1170).all fun (name,x,y,w,h) => hit touchPress 1170 (x+w/2) (y+h/2) == some name
#guard hit touchPress 1170 10 10 == some "popupOutside" && hit touchPress 1170 5 2500 == some "popupOutside"
-- Below the press when it fits; inside the window across.
#guard touchPress.popupY == 1200+48 && touchPress.popupX + 810 ≤ 1170 - 48 + 48
-- A press near the bottom puts the menu above it; a press at the left edge keeps it inside.
#guard let s := ({scale := 3} : Shell).openPopup "https://example.test/a" true 1170 2532 10 2500
  s.popupY + popupHeight s ≤ 2500 && s.popupX == 48
-- Not on a link, or on the chrome: no menu.
#guard !popupAccepts {scale := 3} none 1170 2532 600 1200 && !popupAccepts {scale := 3} (some "x") 1170 2532 600 10
#guard popupAccepts {scale := 3} (some "https://example.test/a") 1170 2532 600 1200
#guard popupAction "popupShare" == some "share" && popupAction "popupTitle" == none
-- A long address is cut to the menu's width.
#guard (popupTitle (({scale := 3} : Shell).openPopup (String.ofList (List.replicate 200 'a')) true 1170 2532 600 1200) 1170).length < 200
-- The state goes to the host and back.
#guard popupShown (Shell.ofJson touchPress.editJson) && (Shell.ofJson touchPress.editJson).popupY == touchPress.popupY
#guard !popupShown (Shell.ofJson touchPress.closePopup.editJson)
-- The list of tabs (the tabs control on iOS): a row for each tab, then New Tab and Close This Tab.
private def tabsPress : Shell :=
  ({scale := 3, tabs := #[{title := "A"},{}], active := 1} : Shell).openTabsPopup true 1170 2532
#guard popupShown tabsPress && popupTitle tabsPress 1170 == "Tabs"
#guard popupRows tabsPress == ["popupTab:0","popupTab:1","popupNewTab","popupCloseTab"]
#guard (popupRows tabsPress).map (popupRowLabel tabsPress) == ["A","Shown: New Tab","New Tab","Close This Tab"]
#guard (popupRows tabsPress).map (popupTabControl tabsPress) == [some "tab:0",some "tab:1",some "newTab",some "close:1"]
#guard (popupBoxes tabsPress 1170).all fun (name,x,y,w,h) => hit tabsPress 1170 (x+w/2) (y+h/2) == some name
#guard tabsPress.popupY ≥ height tabsPress 1170 && tabsPress.popupX + 810 ≤ 1170
#guard popupShown (Shell.ofJson tabsPress.editJson) && !popupShown (Shell.ofJson tabsPress.closePopup.editJson)
#guard !pressable tabsPress "popupCopy" && pressable tabsPress "popupNewTab" && !pressable touchPress "popupNewTab"
-- Many tabs: the list stops at popupTabRows.
#guard (popupRows (({scale := 3, tabs := Array.replicate 30 {}} : Shell).openTabsPopup true 1170 2532)).length == popupTabRows + 2
-- The menu is drawn over the chrome's nodes.
#guard (nodes touchPress 1170).length > (nodes touchPress.closePopup 1170).length

-- The tap highlight: drawn over the page, and the frame is a plain frame.
#guard (Shell.ofJson (.object [("linkPress",.array [.number "10",.number "300",.number "120",.number "40"])])).linkPress == some (10,300,120,40)
#guard drawsOverPage {linkPress := some (10,300,120,40)} && !drawsOverPage {}
#guard (nodes {linkPress := some (10,300,120,40)} 1170).length > (nodes {} 1170).length
-- The progress bar: a solid bar to loadPermille of the width.
-- On an iPhone (scale 3) with Boring mode on: 9 backing pixels (3 points) high, systemBlue,
-- along the bottom edge of the chrome.
private def loadingPhone : Shell :=
  Shell.ofJson (.object [("scale",.number "3"),("loading",.bool true),("platform",.string "ios"),
    ("loadProgress",.object [("elapsedMs",.number "3000"),("document",.bool false)])])
#guard loadingPhone.platform == "ios" && loadingPhone.boringMode && loadingPhone.scale == 3
private def drawsNode (ns : List Rendering.Node) (n : Rendering.Node) : Bool :=
  ns.any (reprStr · == reprStr n)
#guard drawsNode (nodes loadingPhone 1170)
  (paint (hex 0 122 255) 0 (height loadingPhone 1170-9) (1170*300/1000) 9)
#guard drawsNode (nodes {loadingPhone with dark := true} 1170)
  (paint (hex 10 132 255) 0 (height loadingPhone 1170-9) (1170*300/1000) 9)
-- Boring mode off, or another platform: the theme's accent.
#guard paintsOf (hex 0 122 255) (nodes {loadingPhone with boringMode := false} 1170) == 0
#guard paintsOf (hex 0 122 255) (nodes {loadingPhone with platform := "mac"} 1170) == 0
#guard !(Shell.ofJson (.object [("boringMode",.bool false)])).boringMode
#guard (Shell.ofJson (.object [("loadProgress",.object [("elapsedMs",.number "3000"),("document",.bool false)])])).loadMs == 3000

/-! Address field menus (issue 1473): paste on a phone. -/
private def longUrl : String := "https://example.test/" ++ String.ofList (List.replicate 2400 'q')
private def unfocusedField : Shell := ({scale := 3, address := "https://example.test/a"} : Shell)
private def addressPress : Shell := unfocusedField.openFieldPopup true 1170 600
#guard popupShown addressPress && popupRows addressPress == ["popupPasteGo","popupCopyAddress"]
#guard (popupRows addressPress).map (popupRowLabel addressPress) == ["Paste and Go","Copy"]
#guard popupTitle addressPress 1170 == "https://example.test/a"
#guard addressPress.popupY ≥ height addressPress 1170
#guard (popupBoxes addressPress 1170).all fun (name,x,y,w,h) => h == 0 || hit addressPress 1170 (x+w/2) (y+h/2) == some name
#guard pressable addressPress "popupPasteGo" && !pressable addressPress "fieldPaste" && !pressable addressPress "popupCopy"
#guard (popupRows addressPress).map fieldAction == [some ("paste","pasteGo"),some ("copy","")]
-- The focused field: the edit menu, with no title; its rows follow the selection.
private def caretField : Shell := {unfocusedField with focused := true, cursor := 5, anchor := 5}
private def editPress : Shell := caretField.openFieldPopup true 1170 600
#guard popupShown editPress && popupRows editPress == ["fieldSelectAll","fieldPaste"] && popupTitle editPress 1170 == ""
#guard (popupBoxes editPress 1170).all fun (name,x,y,w,h) => h == 0 || hit editPress 1170 (x+w/2) (y+h/2) == some name
#guard popupRows ({caretField with anchor := 2}.openFieldPopup true 1170 600) == ["fieldCut","fieldCopy","fieldPaste","fieldSelectAll"]
#guard popupRows ({caretField with anchor := 0, cursor := 22}.openFieldPopup true 1170 600) == ["fieldCut","fieldCopy","fieldPaste"]
#guard popupRows ({caretField with address := "", cursor := 0, anchor := 0}.openFieldPopup true 1170 600) == ["fieldPaste"]
#guard (popupRows editPress).map (popupRowLabel editPress) == ["Select All","Paste"]
-- The state goes to the host and back; an edit or a key closes the menu.
#guard popupShown (Shell.ofJson editPress.editJson) && (Shell.ofJson editPress.editJson).popupField == "edit"
#guard !popupShown (editPress.edit "selectAll").1 && !popupShown (editPress.key 123) && !popupShown editPress.closePopup
-- Not on a shown menu or a folded chrome.
#guard fieldPopupAccepts unfocusedField (some "address") && !fieldPopupAccepts addressPress (some "address")
/-! The edit menu of a page text control (issue 1518): Select All and Paste, no title; a row asks
the host for a page edit. Only while the page says a text control has the focus. -/
private def pagePress : Shell := unfocusedField.openPagePopup true 1170 2532 600 1200
#guard popupShown pagePress && popupRows pagePress == ["pageSelectAll","pagePaste"] && popupTitle pagePress 1170 == ""
#guard (popupRows pagePress).map (popupRowLabel pagePress) == ["Select All","Paste"]
#guard (popupRows pagePress).map fieldAction == [some ("pageEdit","selectAll"),some ("pageEdit","paste")]
#guard (popupBoxes pagePress 1170).all fun (name,x,y,w,h) => h == 0 || hit pagePress 1170 (x+w/2) (y+h/2) == some name
#guard pressable pagePress "pagePaste" && !pressable pagePress "fieldPaste" && !pressable editPress "pagePaste"
#guard (Shell.ofJson pagePress.editJson).popupField == "page" && !popupShown pagePress.closePopup
#guard pagePopupAccepts unfocusedField true 1170 2532 600 1200 && !pagePopupAccepts unfocusedField false 1170 2532 600 1200
#guard !pagePopupAccepts pagePress true 1170 2532 600 1200 && !pagePopupAccepts unfocusedField true 1170 2532 600 10
#guard !fieldPopupAccepts unfocusedField (some "reload") && !fieldPopupAccepts {unfocusedField with collapse := 50} (some "address")
-- A paste of a long wrapped address: the line breaks and the white space around them go, and the
-- whole text is in the field with the caret at its end.
private def wrapped : String := (String.ofList (longUrl.toList.take 1000)) ++ "\n   " ++ String.ofList (longUrl.toList.drop 1000)
#guard ((caretField.edit "selectAll").1.edit "paste" wrapped).1.address == longUrl
#guard ((caretField.edit "selectAll").1.edit "paste" wrapped).1.cursor == longUrl.length
#guard (unfocusedField.edit "pasteGo" ("  " ++ wrapped ++ "\n")).2 == some longUrl

end WebShell
