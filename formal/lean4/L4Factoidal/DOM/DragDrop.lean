/-
L4Factoidal.DOM.DragDrop: the decisions of the drag-and-drop processing model (HTML §6.11.5)
for a drag that the user makes with a pointer. The page's host (`Hosts.PageEvents`) fires the
events in the order that these functions give; the drag data store is the prelude's
(`DataTransfer`, HTML §6.11.2 to §6.11.4). Issue: https://github.com/danbri/factoidal-core/issues/1532.

- The source of a drag (HTML §6.11.5 "If the user is attempting to drag an element, ...";
  §6.11.7 the `draggable` attribute): the innermost inclusive ancestor of the pressed node
  whose `draggable` IDL attribute is true. A press in a text control, a `select` with
  `multiple`, or an editable region starts a text selection, not a drag (what Chrome and
  Firefox do: WPT `html/editing/dnd/interactiveelements/`).
- The drag threshold: the pointer moves 4 CSS px or more in x or y from the press (Blink's
  `kDragThreshold`; HTML leaves the gesture to the user agent).
- The initial `dropEffect` of `dragenter` and `dragover` from `effectAllowed` (HTML §6.11.5,
  table "dropEffect" of "fire a DND event"), and the current drag operation after
  `dragover` (HTML §6.11.5 step "Otherwise, if the current target element is a DOM element,
  ... fire a DND event named dragover", the table of `effectAllowed` and `dropEffect`).
- The current target element is the element under the pointer (the immediate user selection).
  HTML §6.11.5 step 4 makes the body the current target when `dragenter` at the element is
  not canceled; Chrome, Firefox and WebKit keep the element, and fire `dragleave` at it when
  the pointer leaves it. The WPT tests require that (`events/pointer-suppression.html`,
  `events/dragenter-dragleave-related-target.html`), so this module follows the engines.
-/
import L4Factoidal.DOM.Forms

namespace L4Factoidal.DOM.DragDrop
open L4Factoidal.DOM
open L4Factoidal.DOM.Forms

/-- The state of an element's `draggable` content attribute (HTML §6.11.7, an enumerated
attribute: "true" and "false", ASCII case-insensitive; the missing and invalid value default
is the auto state). -/
inductive Draggable where
  | yes | no | auto
  deriving Repr, BEq, Inhabited

def draggableState (d : Dom) (k : NodeId) : Draggable :=
  match (attr? d k "draggable").map Dom.asciiLower with
  | some "true" => .yes
  | some "false" => .no
  | _ => .auto

/-- The `draggable` IDL attribute (HTML §6.11.7): true for the true state; in the auto state,
true for an `img` element and for an `a` element with an `href` attribute. -/
def draggable (d : Dom) (k : NodeId) : Bool :=
  (d.get k).type == .element &&
  match draggableState d k with
  | .yes => true
  | .no => false
  | .auto => isHtml d k ["img"] || (isHtml d k ["a"] && (attr? d k "href").isSome)

/-- A text control for a press and a drop (HTML §4.10.5.1: the `input` types whose value is
edited as text, and `textarea`). -/
def textControl (d : Dom) (k : NodeId) : Bool :=
  isHtml d k ["textarea"] ||
  isHtml d k ["input"] && ["text", "search", "url", "tel", "email", "password", "number"].contains (inputType d k)

/-- The state of the `contenteditable` attribute of the nearest inclusive ancestor that has
one: an editing host (HTML §6.8.1) or a node inside one. -/
def editable (d : Dom) (k : NodeId) : Bool := Id.run do
  let mut n := k
  for _ in [0:d.size] do
    let x := d.get n
    if x.type == .element then
      match (attr? d n "contenteditable").map Dom.asciiLower with
      | some "" | some "true" | some "plaintext-only" => return true
      | some "false" => return false
      | _ => pure ()
    match x.parent with
    | some p => n := p
    | none => return false
  return false

/-- A press at `k` starts a text selection or works the control, not a drag: `k` is a text
control, a `select` (its list opens or its options are chosen), or in an editable region
(Chrome: no `dragstart` from these, WPT `interactiveelements/draggable_input_text.html`,
`draggable_select.html`, `draggable_select_multiple.html`). -/
def pressSelects (d : Dom) (k : NodeId) : Bool :=
  textControl d k || isHtml d k ["select"] || editable d k

/-- The source node of a drag that starts with a press at `k`: the innermost inclusive
ancestor whose `draggable` IDL attribute is true; none when the press starts a text
selection. The walk is bounded by the arena's size. -/
def source (d : Dom) (k : NodeId) : Option NodeId := Id.run do
  if pressSelects d k then return none
  let mut n := k
  for _ in [0:d.size + 1] do
    if draggable d n then return some n
    match (d.get n).parent with
    | some p => n := p
    | none => return none
  return none

/-- The drag threshold of a mouse (CSS px). -/
def threshold : Nat := 4

/-- The pointer has moved far enough from the press at (`x0`, `y0`) to start a drag. -/
def beyond (x0 y0 x y : Int) : Bool :=
  (x - x0).natAbs ≥ threshold || (y - y0).natAbs ≥ threshold

/-- What the user drags, for the initial `dropEffect` of an uninitialized `effectAllowed`. -/
inductive Kind where
  /-- an `a` element with an `href` attribute -/
  | link
  /-- a selection in a text control -/
  | controlText
  /-- anything else (an element, a selection outside a text control) -/
  | other
  deriving Repr, BEq, Inhabited

def kindOf (d : Dom) (src : NodeId) : Kind :=
  if isHtml d src ["a"] && (attr? d src "href").isSome then .link
  else if textControl d src then .controlText
  else .other

/-- The items a drag data store starts with for a dragged element (HTML §6.11.5 step 3: the
user agent adds the dragged element's data): for an `img`, "text/uri-list" with its URL; for
an `a` with `href`, "text/uri-list" and "text/plain" with its URL. Each pair is the format and
the IDL attribute (`src`, `href`) whose value, the absolute URL, the prelude reads. Other
elements start with no item (WPT `interactiveelements/draggable_button.html`). -/
def initialItems (d : Dom) (src : NodeId) : List (String × String) :=
  if isHtml d src ["img"] && (attr? d src "src").isSome then [("text/uri-list", "src")]
  else if kindOf d src == .link then [("text/uri-list", "href"), ("text/plain", "href")]
  else []

/-- The values of `effectAllowed` (HTML §6.11.3). -/
def effectsAllowed : List String :=
  ["none", "copy", "copyLink", "copyMove", "link", "linkMove", "move", "all", "uninitialized"]

/-- The values of `dropEffect` (HTML §6.11.3). -/
def dropEffects : List String := ["none", "copy", "link", "move"]

/-- The `dropEffect` that `dragenter` and `dragover` start with (HTML §6.11.5, "fire a DND
event", the table keyed by `effectAllowed`; where the table offers a choice by platform
conventions, the first operation named). -/
def initialDropEffect (effectAllowed : String) (kind : Kind) : String :=
  match effectAllowed with
  | "none" => "none"
  | "copy" | "copyLink" | "copyMove" | "all" => "copy"
  | "link" | "linkMove" => "link"
  | "move" => "move"
  | _ => match kind with
    | .link => "link"
    | .controlText => "move"
    | .other => "copy"

/-- The current drag operation after a canceled `dragover` (HTML §6.11.5, the table of
`effectAllowed` and `dropEffect`): the `dropEffect` when `effectAllowed` allows it, else
"none". -/
def operation (effectAllowed dropEffect : String) : String :=
  let allows : List String := match dropEffect with
    | "copy" => ["uninitialized", "copy", "copyLink", "copyMove", "all"]
    | "link" => ["uninitialized", "link", "copyLink", "linkMove", "all"]
    | "move" => ["uninitialized", "move", "copyMove", "linkMove", "all"]
    | _ => []
  if allows.contains effectAllowed then dropEffect else "none"

/-- The current drag operation after a `dragover` at a text control or an editable region
that was not canceled, when the data has a "text/plain" item (HTML §6.11.5: "copy" or "move"
as the platform's conventions say): "move" for a selection of a text control, else "copy",
when `effectAllowed` allows it. -/
def textOperation (effectAllowed : String) (kind : Kind) : String :=
  let want := if kind == .controlText then "move" else "copy"
  let got := operation effectAllowed want
  if got != "none" then got
  else operation effectAllowed (if want == "move" then "copy" else "move")

/-- The target accepts dropped text by default: a text control that is not disabled or
read-only (HTML §6.11.5 "If the current target element is a text control ..."). An editable
region is also such a target in HTML; a drop there is not done yet
(https://github.com/danbri/factoidal-core/issues/1532), so it is not counted here: the
expected failure `acceptsText_editable_gap` below names that gap. -/
def acceptsText (d : Dom) (k : NodeId) : Bool :=
  textControl d k && (attr? d k "disabled").isNone && (attr? d k "readonly").isNone

/-- The state of a drag of one pointer. -/
structure Drag where
  source : NodeId
  kind : Kind := .other
  /-- `effectAllowed` as `dragstart` left it. -/
  effectAllowed : String := "uninitialized"
  /-- The drag data store has a "text/plain" item of kind text (after `dragstart`). -/
  hasText : Bool := false
  /-- The current target element (the immediate user selection, see the module text). -/
  current : Option NodeId := none
  /-- The current drag operation. -/
  op : String := "none"
  deriving Repr, BEq, Inhabited

/-- The drag phase of the mouse. -/
inductive Phase where
  | idle
  /-- A press that may start a drag of `source`, at (`x`, `y`). -/
  | armed (source : NodeId) (x y : Int)
  | dragging (d : Drag)
  deriving Repr, BEq, Inhabited

/-- The answer of the prelude after a drag event: `effectAllowed`, `dropEffect` and whether the
store has a "text/plain" item ("1" or "0"), separated by spaces. -/
structure Echo where
  effectAllowed : String := "uninitialized"
  dropEffect : String := "none"
  hasText : Bool := false
  deriving Repr, BEq, Inhabited

def Echo.parse (s : String) : Echo :=
  match s.splitOn " " with
  | [ea, de, t] =>
    { effectAllowed := if effectsAllowed.contains ea then ea else "uninitialized",
      dropEffect := if dropEffects.contains de then de else "none", hasText := t == "1" }
  | _ => {}

/-- The mode of the drag data store for an event (HTML §6.11.5 "fire a DND event"): read/write
for `dragstart`, read-only for `drop`, protected for the others. -/
def mode (type : String) : String :=
  if type == "dragstart" then "rw" else if type == "drop" then "ro" else "p"

/-- The `dropEffect` an event starts with (HTML §6.11.5 "fire a DND event"): "none" for
`dragstart`, `drag` and `dragleave`; the current drag operation for `drop` and `dragend`;
from `effectAllowed` for `dragenter` and `dragover`. -/
def eventDropEffect (type : String) (g : Drag) : String :=
  if type == "dragenter" || type == "dragover" then initialDropEffect g.effectAllowed g.kind
  else if type == "drop" || type == "dragend" then g.op
  else "none"

/-! ### Checks -/

/-- A small document: `<div contenteditable>` (node 1) with a text child (node 2), and a
`textarea` (node 3), under the document (node 0). -/
private def sample : Dom :=
  { nodes := #[
      { type := .document, kids := #[1, 3] },
      { ns := some htmlNS, lname := "div", attrs := #[{ lname := "contenteditable", value := "" }], parent := some 0, kids := #[2] },
      { type := .text, data := "x", parent := some 1 },
      { ns := some htmlNS, lname := "textarea", parent := some 0 }] }

#guard initialItems sample 3 == []
#guard acceptsText sample 3
#guard editable sample 2
#guard source sample 2 == none
-- Expected failure (https://github.com/danbri/factoidal-core/issues/1532): a drop of text on an
-- editing host is not inserted yet, so an editable region does not accept dropped text. When
-- it does, this check fails: change it to `acceptsText sample 1` and close the item.
#guard acceptsText sample 1 == false
-- Expected failure (https://github.com/danbri/factoidal-core/issues/1532): a drag of selected
-- text (in a text control or in the document) is not started; a press in a text control
-- starts a selection only (WPT `drop/002.xhtml`, `009.xhtml`, `016.xhtml`, `019.xhtml`). When a
-- selection drag is done, a press on the selected text of the `textarea` gives a source.
#guard source sample 3 == none

#guard initialDropEffect "uninitialized" .link == "link"
#guard initialDropEffect "uninitialized" .other == "copy"
#guard initialDropEffect "copyMove" .other == "copy"
#guard initialDropEffect "linkMove" .other == "link"
#guard operation "copy" "copy" == "copy"
#guard operation "copy" "move" == "none"
#guard operation "linkMove" "move" == "move"
#guard operation "all" "link" == "link"
#guard operation "none" "copy" == "none"
#guard operation "uninitialized" "none" == "none"
#guard textOperation "move" .other == "move"
#guard textOperation "uninitialized" .other == "copy"
#guard textOperation "link" .other == "none"
#guard (Echo.parse "copyMove move 1") == { effectAllowed := "copyMove", dropEffect := "move", hasText := true }
#guard (Echo.parse "dummy x 0").effectAllowed == "uninitialized"
#guard beyond 10 10 13 13 == false
#guard beyond 10 10 14 10 == true
#guard mode "dragstart" == "rw" && mode "drop" == "ro" && mode "dragover" == "p"

/-- Kind: correctness theorem. Says: the current drag operation after a canceled `dragover`
is "none" or the `dropEffect` the page set. Does not say: that the drop happens. -/
theorem operation_none_or_self (ea de : String) :
    operation ea de = "none" ∨ operation ea de = de := by
  unfold operation
  by_cases h : (match de with
    | "copy" => ["uninitialized", "copy", "copyLink", "copyMove", "all"]
    | "link" => ["uninitialized", "link", "copyLink", "linkMove", "all"]
    | "move" => ["uninitialized", "move", "copyMove", "linkMove", "all"]
    | _ => ([] : List String)).contains ea = true
  · exact Or.inr (by simp only [h, if_true])
  · exact Or.inl (by simp only [h]; rfl)

/-- Kind: correctness theorem. Says: `effectAllowed` "none" allows no drop operation. -/
theorem operation_none_allowed (de : String) : operation "none" de = "none" := by
  unfold operation
  split <;> simp

end L4Factoidal.DOM.DragDrop
