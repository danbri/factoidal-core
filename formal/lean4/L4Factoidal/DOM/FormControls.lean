/-
L4Factoidal.DOM.FormControls — what a form's script interface reads from the tree: the form
owner of a control, the controls of a form, the options of a `select` and which are selected,
and the labels of a control (HTML §4.10).

Specification: HTML Living Standard §4.10.2 (categories: listed, labelable), §4.10.3 (the
`elements` collection), §4.10.4 (labels), §4.10.7 (the `select` element: list of options,
selectedness, display size), §4.10.18.3 (form owner).

The collections that scripts see (`form.elements`, `select.options`, `select.selectedOptions`,
`control.labels`) are these functions of the tree, asked for when read.

Selectedness: an `option`'s selectedness is its `selected` attribute until a script sets it
(the dirtiness flag); the arena keeps a set value in `Node.checkedness`, as for an `input`'s
checkedness. A `select` without `multiple` and with display size 1 in which no option was
ever set by script shows its first option that is not disabled (the selectedness setting
algorithm's rule), and never has more than one selected option.
-/
import L4Factoidal.DOM.Forms
import L4Factoidal.DOM.Shadow

namespace L4Factoidal.DOM.FormControls
open L4Factoidal.DOM L4Factoidal.DOM.Forms

/-- Listed elements (HTML §4.10.2): the controls of `form.elements` and `fieldset.elements`. -/
def listed (d : Dom) (k : NodeId) : Bool :=
  isHtml d k ["button", "fieldset", "input", "object", "output", "select", "textarea"]

/-- The form owner (HTML §4.10.18.3 "reset the form owner"): for a connected listed element
with a `form` attribute, the first element of its tree with that ID when it is a `form`
(and no owner otherwise); else the nearest ancestor `form`. -/
def formOwner (d : Dom) (k : NodeId) : Option NodeId :=
  match (if listed d k && d.connected k then attr? d k "form" else none) with
  | some id =>
    match (if id.isEmpty then none else d.getElementById (d.root k) id) with
    | some f => if isHtml d f ["form"] then some f else none
    | none => none
  | none => Forms.formOwner d k

/-- The controls of `form.elements` (HTML §4.10.3): the listed elements whose form owner is
the form, except image buttons, in tree order. -/
def formElements (d : Dom) (f : NodeId) : Array NodeId :=
  (d.treeOrder (d.root f) false).filter fun k =>
    listed d k && !(isHtml d k ["input"] && inputType d k == "image") && formOwner d k == some f

private def optionBoundary (d : Dom) (id : NodeId) : Bool :=
  isHtml d id ["select", "hr", "datalist", "option"]

private def optionWalk (d : Dom) : Nat → List (NodeId × Bool) → Array NodeId → Array NodeId
  | 0, _, out => out
  | _ + 1, [], out => out
  | fuel + 1, (id, inGroup) :: rest, out =>
    let out := if isHtml d id ["option"] then out.push id else out
    if optionBoundary d id then optionWalk d fuel rest out
    else
      let isGroup := isHtml d id ["optgroup"]
      if inGroup && isGroup then optionWalk d fuel rest out
      else
        let children := (d.get id).kids.toList.map fun child => (child, inGroup || isGroup)
        optionWalk d fuel (children ++ rest) out

/-- After visiting a boundary, the scan advances straight to the next node
outside its subtree. An option on the boundary itself can be collected. -/
private theorem optionWalk_skips_boundary (d : Dom) (fuel id : Nat) (inGroup : Bool)
    (rest : List (NodeId × Bool)) (out : Array NodeId) (bound : optionBoundary d id = true) :
    optionWalk d (fuel + 1) ((id, inGroup) :: rest) out =
      optionWalk d fuel rest (if isHtml d id ["option"] then out.push id else out) := by
  simp [optionWalk, bound]

/-- An optgroup inside another optgroup blocks all of its children. -/
private theorem optionWalk_skips_nested_group (d : Dom) (fuel id : Nat)
    (rest : List (NodeId × Bool)) (out : Array NodeId) (bound : optionBoundary d id = false)
    (group : isHtml d id ["optgroup"] = true) :
    optionWalk d (fuel + 1) ((id, true) :: rest) out =
      optionWalk d fuel rest (if isHtml d id ["option"] then out.push id else out) := by
  simp [optionWalk, bound, group]

#print axioms optionWalk_skips_boundary
#print axioms optionWalk_skips_nested_group

/-- The list of options of a select (HTML §4.10.7), in tree order. Ordinary
wrappers are transparent. Nested selects, rules, datalists, options and a second
optgroup on the same path do not contribute descendants. -/
def optionList (d : Dom) (sel : NodeId) : Array NodeId :=
  optionWalk d (d.size + 1) ((d.get sel).kids.toList.map (·, false)) #[]

/-- The select that owns an option, if a nearest select is reached without
crossing an option-list boundary or two optgroups (HTML §4.10.10). -/
def optionSelect (d : Dom) (id : NodeId) : Option NodeId := Id.run do
  let mut current := (d.get id).parent
  let mut inGroup := false
  for _ in [0:d.size] do
    let some ancestor := current | return none
    if isHtml d ancestor ["select"] then return some ancestor
    if optionBoundary d ancestor then return none
    if isHtml d ancestor ["optgroup"] then
      if inGroup then return none
      inGroup := true
    current := (d.get ancestor).parent
  return none

/-- An option's selectedness: the value a script set, else the `selected` attribute. -/
def selectedness (d : Dom) (o : NodeId) : Bool :=
  match (d.get o).checkedness with
  | some v => v
  | none => (attr? d o "selected").isSome

/-- An option can be disabled by its own attribute or the first optgroup
above it, stopping at the same elements that bound the list of options. -/
def optionDisabled (d : Dom) (o : NodeId) : Bool := Id.run do
  if (attr? d o "disabled").isSome then return true
  let mut current := (d.get o).parent
  for _ in [0:d.size] do
    let some ancestor := current | return false
    if optionBoundary d ancestor then return false
    if isHtml d ancestor ["optgroup"] then return (attr? d ancestor "disabled").isSome
    current := (d.get ancestor).parent
  return false

/-- A non-negative integer attribute value: ASCII digits only (leading whitespace allowed). -/
def natAttr (s : String) : Option Nat :=
  let t := (s.toList.dropWhile fun c => c == ' ' || c == '\t' || c == '\n' || c == '\x0C' || c == '\r')
  let t := match t with | '+' :: r => r | r => r
  let ds := t.takeWhile fun c => '0' ≤ c && c ≤ '9'
  if ds.isEmpty then none else some (ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

/-- The display size of a `select` (HTML §4.10.7): its `size` when a positive integer, else
4 with `multiple` and 1 without. -/
def displaySize (d : Dom) (sel : NodeId) : Nat :=
  match (attr? d sel "size").bind natAttr with
  | some n => if n == 0 then (if (attr? d sel "multiple").isSome then 4 else 1) else n
  | none => if (attr? d sel "multiple").isSome then 4 else 1

/-- After the option.selected setter clears an option, a one-row select
with no selected option selects its first enabled option. The select's own
value and selectedIndex setters can deliberately leave the selection empty. -/
def optionFallbackAfterClear (d : Dom) (id : NodeId) : Option NodeId := do
  let sel ← optionSelect d id
  if (attr? d sel "multiple").isSome || displaySize d sel != 1 then none
  else
    let opts := optionList d sel
    if opts.any (selectedness d) then none else opts.find? (fun o => !optionDisabled d o)

/-- The selected options of a `select`, in tree order. With `multiple`: every option whose
selectedness is true. Without: the last such option; or, when there is none, the display
size is 1 and no option's selectedness was ever set by a script, the first option that is
not disabled. -/
def selectedOptions (d : Dom) (sel : NodeId) : Array NodeId :=
  let opts := optionList d sel
  let on := opts.filter (selectedness d)
  if (attr? d sel "multiple").isSome then on
  else match on.back? with
    | some o => #[o]
    | none =>
      if displaySize d sel == 1 && opts.all (fun o => (d.get o).checkedness.isNone) then
        match opts.find? (fun o => !optionDisabled d o) with
        | some o => #[o]
        | none => #[]
      else #[]

/-- A select shown as a list box (HTML §4.10.7 "rendering": `multiple`, or a display size
above 1) that is not disabled. -/
def listBoxSelect (d : Dom) (k : NodeId) : Bool :=
  isHtml d k ["select"] && ((attr? d k "multiple").isSome || displaySize d k > 1) && !disabledControl d k

/-- The option at height `y` (CSS px, from the top of the client box) of list box `sel`
whose client box is `h` px high: the rows are the options in list order, the display size
of them in the box, the first at the top (no scroll offset is read). `none` for a disabled
option, a row past the last option, or `h` = 0. -/
def listBoxRow (d : Dom) (sel : NodeId) (y h : Nat) : Option NodeId :=
  if !listBoxSelect d sel || h == 0 then none else
  let row := y * displaySize d sel / h
  match (optionList d sel)[row]? with
  | some o => if optionDisabled d o then none else some o
  | none => none

/-- The labels of a labelable element (HTML §4.10.4): the `label` elements of its tree whose
labeled control it is, in tree order. -/
def labelsOf (d : Dom) (k : NodeId) : Array NodeId :=
  if !labelable d k then #[]
  else (d.treeOrder (d.root k) false).filter fun l => isHtml d l ["label"] && labeledControl d l == some k

def wire (ks : Array NodeId) : String := " ".intercalate (ks.toList.map toString)

/-- `node_query` op 186: "f" the form owner of `k` ("" for none); "e" the elements of form
`k`; "o" the options of select `k`; "s" its selected options; "p" the select that owns
option `k`; "r" the fallback after clearing option `k`; "l" the labels of `k`; "c" the
labeled control of label `k` ("" for none); "x" the selectedness of option `k` ("1" or "0"). -/
def answer (d : Dom) (k : NodeId) (q : String) : String :=
  match q with
  | "f" => match formOwner d k with | some f => toString f | none => ""
  | "e" => wire (formElements d k)
  | "o" => wire (optionList d k)
  | "s" => wire (selectedOptions d k)
  | "p" => (optionSelect d k).map toString |>.getD ""
  | "r" => (optionFallbackAfterClear d k).map toString |>.getD ""
  | "l" => wire (labelsOf d k)
  | "c" => match labeledControl d k with | some c => toString c | none => ""
  | "x" => if selectedness d k then "1" else "0"
  | q =>
    -- "y<y>,<h>": the option of list box `k` at height y of a client box h high (`listBoxRow`)
    match q.toList with
    | 'y' :: rest => match (String.ofList rest).splitOn "," with
      | [y, h] => match y.toNat?, h.toNat? with
        | some y, some h => (listBoxRow d k y h).map toString |>.getD ""
        | _, _ => ""
      | _ => ""
    | _ => ""

/-! ## Implicit submission (HTML §4.10.21.2) -/

/-- A submit button (HTML §4.10.6): a `button` whose type is submit, an `input` of type
submit or image. -/
def submitButton (d : Dom) (k : NodeId) : Bool :=
  isHtml d k ["button"] && buttonType d k == "submit" ||
    isHtml d k ["input"] && (inputType d k == "submit" || inputType d k == "image")

/-- The form's default button: its first submit button in tree order (an image button
included). -/
def defaultButton (d : Dom) (f : NodeId) : Option NodeId :=
  (d.treeOrder (d.root f) false).find? fun k => submitButton d k && formOwner d k == some f

/-- The fields that block implicit submission: `input` elements of these types. -/
def blocksImplicit (d : Dom) (k : NodeId) : Bool :=
  isHtml d k ["input"] && ["text", "search", "url", "tel", "email", "password", "date", "month", "week",
    "time", "datetime-local", "number"].contains (inputType d k)

/-- What Enter in a field does. -/
inductive Implicit where
  /-- a click at the form's default button (its activation behaviour submits the form) -/
  | click (button : NodeId)
  /-- the form is submitted from itself (it has no submit button) -/
  | submit (form : NodeId)
  deriving Repr, BEq, Inhabited

/-- Implicit submission (HTML §4.10.21.2) of Enter in `field`: a field that blocks implicit
submission and has a form owner. When the form has a default button: a click at it, unless it
is disabled (then nothing). When it has none: the form is submitted, unless more than one of
its fields block implicit submission. `none` for anything else (a `textarea`, a checkbox, a
field with no form). -/
def implicitSubmission (d : Dom) (field : NodeId) : Option Implicit :=
  if !blocksImplicit d field then none else
  match formOwner d field with
  | none => none
  | some f =>
    match defaultButton d f with
    | some b => if disabledControl d b then none else some (.click b)
    | none => if ((formElements d f).filter (blocksImplicit d)).size ≤ 1 then some (.submit f) else none

/-! ## Selectedness as state: the selectedness setting algorithm (HTML §4.10.7, §4.10.10)

HTML §4.10.10: "The selectedness of an `option` element is a boolean state, initially false."
and "The dirtiness of an `option` element is a boolean state, initially false." It "controls
whether adding or removing the `selected` content attribute has any effect."

The arena keeps a selectedness in `Node.checkedness` (`some v`); `none` means the selectedness
that the parser gave (`selectedOptions` above computes it: the last option with a `selected`
attribute, else the first enabled option when the display size is 1). An option's dirtiness is
`Node.dirtyValue.isSome` (an option has no dirty value of its own; the form reset algorithm
clears both, `Forms.resetForm`).

Before a change that can change a select's list of options or its selectedness, `materialize`
writes the selectedness of each option of the select as `some`, so that the steps after the
change see the state the parser left, and not a state recomputed from the new attributes. -/

/-- An option's dirtiness (HTML §4.10.10): `Node.dirtyValue.isSome` on an `option`. -/
def optionDirty (d : Dom) (o : NodeId) : Bool := (d.get o).dirtyValue.isSome

/-- Set an option's selectedness, and its dirtiness when `dirty`. -/
def setSelectedness (d : Dom) (o : NodeId) (v : Bool) (dirty : Bool := false) : Dom :=
  d.setNode o fun x => { x with checkedness := some v, dirtyValue := if dirty then some "" else x.dirtyValue }

/-- The select whose list of options would hold a child of `p` (the walk of `optionSelect`,
from `p` itself): `p` when it is a `select`; none when `p` is an option-list boundary. -/
def selectOfContainer (d : Dom) (p : NodeId) : Option NodeId := Id.run do
  let mut current := some p
  let mut inGroup := false
  for _ in [0:d.size] do
    let some ancestor := current | return none
    if isHtml d ancestor ["select"] then return some ancestor
    if optionBoundary d ancestor then return none
    if isHtml d ancestor ["optgroup"] then
      if inGroup then return none
      inGroup := true
    current := (d.get ancestor).parent
  return none

/-- Write the selectedness of every option of `sel` as `some`, when none is written yet. -/
def materialize (d : Dom) (sel : NodeId) : Dom :=
  let opts := optionList d sel
  if opts.any (fun o => (d.get o).checkedness.isSome) then d
  else
    let on := selectedOptions d sel
    opts.foldl (fun d o => d.setNode o fun x => { x with checkedness := some (on.contains o) }) d

/-- The selectedness setting algorithm (HTML §4.10.7), steps 1 to 6: with `multiple`, nothing;
else every selected option but the last in the list of options is unselected, and when none is
selected and the display size is 1, the first option that is not disabled is selected. -/
def settingAlgorithm (d : Dom) (sel : NodeId) : Dom :=
  if (attr? d sel "multiple").isSome then d else
  let opts := optionList d sel
  let (d, last, first) := opts.foldl (fun (acc : Dom × Option NodeId × Option NodeId) o =>
    let (d, last, first) := acc
    let on := selectedness d o
    let d := if on then (match last with | some l => setSelectedness d l false | none => d) else d
    (d, if on then some o else last, if first.isNone && !optionDisabled d o then some o else first))
    (d, none, none)
  if last.isNone && displaySize d sel == 1 then
    match first with | some f => setSelectedness d f true | none => d
  else d


/-! ## `selectedcontent` (HTML §4.10.17) -/

/-- "Recalculate a selectedcontent element's disabledness": the nearest select ancestor of
`sc`, when no ancestor is an `option` or a `selectedcontent` and no second select is above
it; else `none` (disabled). -/
def selectedContentSelect (d : Dom) (sc : NodeId) : Option NodeId := Id.run do
  let mut nearest : Option NodeId := none
  let mut cur := (d.get sc).parent
  for _ in [0:d.size] do
    let some a := cur | return nearest
    if isHtml d a ["select"] then
      if nearest.isSome then return none
      nearest := some a
    else if isHtml d a ["option", "selectedcontent"] then return none
    cur := (d.get a).parent
  return nearest

/-- The enabled `selectedcontent` descendants of `sel`, in tree order. -/
def selectedContents (d : Dom) (sel : NodeId) : Array NodeId :=
  (d.treeOrder sel false).filter fun k => isHtml d k ["selectedcontent"] && selectedContentSelect d k == some sel

/-- Nodes that "clone an option's children" leaves out: `script` (HTML or SVG), `frame`,
`iframe`, `embed`, `object`. -/
def excludedFromSelectedContent (d : Dom) (k : NodeId) : Bool :=
  isHtml d k ["script", "frame", "iframe", "embed", "object"] ||
    ((d.get k).lname == "script" && (d.get k).ns == some "http://www.w3.org/2000/svg")

/-- The children of `a` and of `b` are equal nodes, pair by pair (`Dom.isEqualNode`), after
the excluded children of `b` are left out. -/
def sameContent (d : Dom) (a b : NodeId) : Bool :=
  let xs := (d.get a).kids
  let ys := (d.get b).kids.filter (!excludedFromSelectedContent d ·)
  xs.size == ys.size && (List.range xs.size).all fun i => d.isEqualNode xs[i]! ys[i]!

/-- `Dom.cloneNode` (deep) of `src`, where an excluded node (`excludedFromSelectedContent`) and
its subtree are not copied, in the light tree and in the clonable shadow trees: "clone it with
its subtree, excluding excluded descendants" (HTML §4.10.17). No copy of an excluded node is
made, so no script sees one (WPT `selectedcontent-does-not-clone-omitted-subtrees.html`). The
same loop over a work list as `Dom.cloneNode`; a template's contents are copied as there. -/
def cloneExcluding (d : Dom) (src : NodeId) : Dom × NodeId := Id.run do
  let (d0, top) := d.cloneSingle src none
  let (d0, shadowWork) := d0.cloneShadowOf src top
  let mut d := d0
  let srcContent := fun (d : Dom) (s c : NodeId) =>
    match (d.get s).content, (d.get c).content with
    | some sc, some cc => (d.get sc).kids.toList.map (·, cc)
    | _, _ => []
  let mut work : List (NodeId × NodeId) := (d.get src).kids.toList.map (·, top) ++ srcContent d src top ++ shadowWork
  for _ in [0:2 * d.size + 2] do
    match work with
    | [] => break
    | (s, cp) :: rest =>
      if excludedFromSelectedContent d s then work := rest; continue
      let (d1, c) := d.cloneSingle s (some (d.get cp).doc)
      let (d1, sw) := (d1.linkChild cp c none).cloneShadowOf s c
      d := d1
      work := (d.get s).kids.toList.map (·, c) ++ srcContent d s c ++ sw ++ rest
  return (d, top)

/-- "Clone an option into a selectedcontent": the children of `sc` are replaced by clones of
the children of `o` without their excluded nodes (`cloneExcluding`). -/
def cloneOptionInto (d : Dom) (o sc : NodeId) : Dom := Id.run do
  let mut d := d.replaceAll none sc
  for k in (d.get o).kids do
    if excludedFromSelectedContent d k then continue
    let (d1, c) := cloneExcluding d k
    d := d1.insert c sc none
  return d

/-- "Update a select's descendant selectedcontent elements" for a select without `multiple`
(HTML §4.10.17): each enabled `selectedcontent` of `sel` shows clones of the children of the
first selected option, or nothing when none is selected. A `selectedcontent` whose children
are already equal to them is left as it is, so a change that keeps the selected option
replaces no node (WPT `selectedcontent-option-insertion.html`). With `multiple` (a clone of
every option) nothing is done yet: https://github.com/danbri/factoidal-core/issues/1534. -/
def updateSelectedContent (d : Dom) (sel : NodeId) : Dom := Id.run do
  if (attr? d sel "multiple").isSome then return d
  -- the content model puts a selectedcontent in the button that is the select's first child
  -- (HTML §4.10.17 "Contexts"); a select whose first element child is not a button is not
  -- scanned, so a change to a select of many options costs no walk of its subtree
  if !((d.get sel).kids.find? (fun k => (d.get k).type == .element)).any (isHtml d · ["button"]) then return d
  let scs := selectedContents d sel
  if scs.isEmpty then return d
  let first := (selectedOptions d sel)[0]?
  let mut d := d
  for sc in scs do
    match first with
    | none => if !(d.get sc).kids.isEmpty then d := d.replaceAll none sc
    | some o => if !sameContent d sc o then d := cloneOptionInto d o sc
  return d

/-- The selectedcontent of every select of a parsed document (the option "children parsed"
and post-connection steps of the parser's insertions, run once at the end). -/
def initialSelectedContent (d : Dom) : Dom := Id.run do
  let mut sels : Array NodeId := #[]
  for k in [0:d.size] do
    if isHtml d k ["selectedcontent"] then
      if let some s := selectedContentSelect d k then
        if !sels.contains s then sels := sels.push s
  return sels.foldl updateSelectedContent d

/-! ## The picker of a drop-down select (HTML §4.10.7, §15.5.16)

A select whose display size is 1 and that has no `multiple` attribute is a drop-down box. Its
picker is open while bit 128 of `Node.states` is set (bit 64 is the modal dialog that blocks
its document, `DOM.Focus.blockingDialog`) (`:open` matches it,
`DOM.Selectors`). The picker is drawn by the engine, the same on every host; no native picker
of the operating system is used. -/

/-- The bit of `Node.states` of an open select picker. -/
def pickerBit : Nat := 128

/-- A drop-down box that the user may open: a select with display size 1, no `multiple`, not
disabled. -/
def dropDown (d : Dom) (k : NodeId) : Bool :=
  isHtml d k ["select"] && (attr? d k "multiple").isNone && displaySize d k == 1 && !disabledControl d k

/-- The picker of select `k` is open. -/
def pickerOpen (d : Dom) (k : NodeId) : Bool := (d.get k).states / pickerBit % 2 == 1

/-- The states of `k` with the picker bit set to `v`. -/
def pickerStates (states : Nat) (v : Bool) : Nat :=
  if (states / pickerBit % 2 == 1) == v then states
  else if v then states + pickerBit else states - pickerBit

#guard pickerStates 72 true == 200 && pickerStates 200 false == 72 && pickerStates 8 false == 8

/-- Unselect every option of `sel` but `keep`. -/
def unselectOthers (d : Dom) (sel keep : NodeId) : Dom :=
  (optionList d sel).foldl (fun d o => if o != keep && selectedness d o then setSelectedness d o false else d) d

/-- What a change did to the selects, read from the arena before it (`Hosts.Dom` fills it
from the command). -/
structure SelectChange where
  /-- the selects whose list of options or selectedness the change can change -/
  sels : Array NodeId := #[]
  /-- the options inserted, in tree order -/
  inserted : Array NodeId := #[]
  /-- the option whose `selected` attribute was added or removed -/
  selectedAttr : Option NodeId := none
  /-- the select whose `multiple` attribute was removed -/
  multipleRemoved : Option NodeId := none
  /-- only the selectedcontent update (the `selectedIndex` and `value` setters set the
  selectedness directly, HTML §4.10.7) -/
  contentOnly : Bool := false
  deriving Inhabited

/-- Before the change: `materialize` each select of the change. -/
def SelectChange.before (c : SelectChange) (d : Dom) : Dom :=
  -- the selectedIndex and value setters write every option's selectedness themselves
  if c.contentOnly then d else c.sels.foldl materialize d

/-- After the change, in the order of HTML §4.10.10 and §4.10.7:
- the option attribute change steps for `selected`: an option whose dirtiness is false takes
  the selectedness the attribute says;
- the select attribute change steps for `multiple` removed: every selected option but the
  first is unselected;
- option insertion: in a select without `multiple`, the last inserted option whose
  selectedness is true stays selected and the others are unselected (WPT
  `inserted-or-removed.html`, "If an OPTION says it is selected, it should be selected after
  it is inserted"; Chrome, Firefox and WebKit do this);
- then the selectedness setting algorithm on each select. -/
def SelectChange.after (c : SelectChange) (d : Dom) : Dom := Id.run do
  let mut d := d
  if let some o := c.selectedAttr then
    if isHtml d o ["option"] && !optionDirty d o then
      d := d.setNode o fun x => { x with checkedness := some (attr? d o "selected").isSome }
  if let some s := c.multipleRemoved then
    if (attr? d s "multiple").isNone then
      if let some first := (optionList d s).find? (selectedness d) then d := unselectOthers d s first
  for s in c.sels do
    if (attr? d s "multiple").isNone && !c.inserted.isEmpty then
      let opts := optionList d s
      -- from the last inserted option back: the first selected one that is in the list (one
      -- membership test for each selected inserted option, so a large insertion stays linear)
      let w := c.inserted.foldr (fun o acc => if acc.isSome then acc
        else if selectedness d o && opts.contains o then some o else none) none
      if let some w := w then d := unselectOthers d s w
    if !c.contentOnly then d := settingAlgorithm d s
    d := updateSelectedContent d s
  return d

/-- The `selected` IDL setter (HTML §4.10.10): set the selectedness to `v` and the dirtiness
to true; then reset the select's selectedness. In a select without `multiple`, setting `true`
unselects the other options first (WPT `select-ask-for-reset.html`, "change selectedness of
option, non multiple"). -/
def setSelectedIdl (d : Dom) (o : NodeId) (v : Bool) : Dom :=
  match optionSelect d o with
  | none => setSelectedness d o v true
  | some s =>
    let d := materialize d s
    let d := setSelectedness d o v true
    let d := if v && (attr? d s "multiple").isNone then unselectOthers d s o else d
    updateSelectedContent (settingAlgorithm d s) s


/-- An option's label (HTML §4.10.10): its `label` attribute when not empty, else its text
with ASCII whitespace stripped and collapsed. -/
def optionLabel (d : Dom) (o : NodeId) : String :=
  match attr? d o "label" with
  | some l => if l.isEmpty then textLabel else l
  | none => textLabel
where textLabel := " ".intercalate ((d.descendantTextContent o).splitToList
    (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0C') |>.filter (!·.isEmpty))

/-- The option that a key with no modifier picks in a select without `multiple` (the
keyboard behaviour of Chrome, Firefox and WebKit; HTML leaves it to the user agent):
ArrowDown and ArrowUp the next and previous enabled option, Home and End the first and last;
a one-character key the next enabled option after the selected one, in order and wrapping,
whose label starts with that character (ASCII case-insensitive). `none` when no option or
the selected one. -/
def keyOption (d : Dom) (sel : NodeId) (key : String) : Option NodeId :=
  if (attr? d sel "multiple").isSome then none else
  let opts := (optionList d sel).filter (!optionDisabled d ·)
  let all := optionList d sel
  let cur := (selectedOptions d sel)[0]?
  let pos := cur.bind fun c => opts.idxOf? c
  let pick : Option NodeId :=
    if key == "ArrowDown" then
      match pos with
      | some i => opts[i + 1]?
      | none => match cur.bind (all.idxOf? ·) with
        | some j => (all.extract (j + 1) all.size).find? (opts.contains ·)
        | none => opts[0]?
    else if key == "ArrowUp" then
      match pos with
      | some i => if i == 0 then none else opts[i - 1]?
      | none => match cur.bind (all.idxOf? ·) with
        | some j => (all.extract 0 j).reverse.find? (opts.contains ·)
        | none => none
    else if key == "Home" then opts[0]?
    else if key == "End" then opts.back?
    else if key.length == 1 && key != " " then
      let c := key.toLower
      let start := match pos with | some i => i + 1 | none => 0
      let rot := opts.extract start opts.size ++ opts.extract 0 start
      rot.find? fun o => ((optionLabel d o).take 1).toString.toLower == c
    else none
  match pick with
  | some o => if cur == some o then none else some o
  | none => none

/-! ## What is proved -/

/-- Says: a `select` without `multiple` never has more than one selected option, whatever
the attributes and the script-set selectedness of its options. Does not say: which one. -/
theorem single_select_at_most_one (d : Dom) (sel : NodeId) (h : (attr? d sel "multiple").isSome = false) :
    (selectedOptions d sel).size ≤ 1 := by
  unfold selectedOptions
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  · split
    · split <;> simp
    · simp

/-- Says: every control of `form.elements` is a listed element whose form owner is that
form: the collection never holds a control that would submit with another form, or with
none. Does not say: completeness beyond the definition (the filter of the whole tree). -/
theorem formElements_owned (d : Dom) (f k : NodeId) (h : k ∈ formElements d f) :
    listed d k = true ∧ formOwner d k = some f := by
  unfold formElements at h
  have h2 := (Array.mem_filter.mp h).2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨h2.1.1, h2.2⟩

/-- Kind: property of `implicitSubmission`. Says: Enter in a field only ever clicks a submit
button that is not disabled and belongs to the field's own form, or submits that form; so a
key in a field can not press another form's button, a plain button, or a disabled one. Does
not say: what the submission then sends (`HTML.FormSubmission.plan`), or that the page did
not cancel the key. -/
theorem implicitSubmission_sound (d : Dom) (field : NodeId) :
    (∀ b, implicitSubmission d field = some (.click b) →
      submitButton d b = true ∧ disabledControl d b = false ∧ ∃ f, formOwner d field = some f ∧ formOwner d b = some f) ∧
    (∀ f, implicitSubmission d field = some (.submit f) → formOwner d field = some f) := by
  unfold implicitSubmission
  constructor
  · intro b h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i f hf
        split at h
        · rename_i b' hb
          split at h
          · cases h
          · rename_i hdis
            cases h
            have hp := Array.find?_some hb
            simp only [Bool.and_eq_true, beq_iff_eq] at hp
            exact ⟨hp.1, by simpa using hdis, f, hf, hp.2⟩
        · split at h <;> cases h
  · intro f h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i f' hf
        split at h
        · split at h <;> cases h
        · split at h
          · cases h; exact hf
          · cases h

/-- Says: each label of a control is a `label` element whose labeled control is that control
(so `label.control` and `control.labels` agree). -/
theorem labelsOf_control (d : Dom) (k l : NodeId) (h : l ∈ labelsOf d k) :
    labeledControl d l = some k := by
  unfold labelsOf at h
  split at h
  · simp at h
  · have h2 := (Array.mem_filter.mp h).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact h2.2

/-! ## Tests -/

private def el (lname : String) (attrs : List (String × String)) (parent : Option NodeId) (kids : List NodeId)
    (checked : Option Bool := none) : Node :=
  { type := .element, ns := some htmlNS, lname, parent, kids := kids.toArray, checkedness := checked,
    attrs := (attrs.map fun (k, v) => ({ lname := k, value := v } : Attr)).toArray }

/-- Document 0 > form#f(1)[input(2), select(3)[option(4), optgroup disabled(5)[option selected(6)], option(7)],
input type=image(8), label for=x(9)], input#x form=f(10), input form=nope(11), form#g(12)[input form=f(13)]. -/
private def tree : Dom :=
  { nodes := #[
      { type := .document, kids := #[1, 10, 11, 12] },
      el "form" [("id", "f")] (some 0) [2, 3, 8, 9],
      el "input" [] (some 1) [],
      el "select" [] (some 1) [4, 5, 7],
      el "option" [] (some 3) [],
      el "optgroup" [("disabled", "")] (some 3) [6],
      el "option" [("selected", "")] (some 5) [],
      el "option" [] (some 3) [],
      el "input" [("type", "image")] (some 1) [],
      el "label" [("for", "x")] (some 1) [],
      el "input" [("id", "x"), ("form", "f")] (some 0) [],
      el "input" [("form", "nope")] (some 0) [],
      el "form" [("id", "g")] (some 0) [13],
      el "input" [("form", "f")] (some 12) []] }

#guard formOwner tree 2 == some 1 && formOwner tree 10 == some 1 && formOwner tree 11 == none && formOwner tree 13 == some 1
#guard formElements tree 1 == #[2, 3, 10, 13] && formElements tree 12 == #[]
#guard optionList tree 3 == #[4, 6, 7]
#guard selectedOptions tree 3 == #[6]
-- no option selected: the first that is not disabled
#guard selectedOptions (tree.setNode 6 fun x => { x with attrs := #[] }) 3 == #[4]
-- a script unselected every option: none
#guard selectedOptions (tree.setNode 6 fun x => { x with checkedness := some false }) 3 == #[]
-- two selected without multiple: the last; with multiple: both
#guard selectedOptions (tree.setNode 4 fun x => { x with checkedness := some true }) 3 == #[6]
#guard selectedOptions ((tree.setNode 4 fun x => { x with checkedness := some true }).setNode 3 fun x =>
  { x with attrs := #[{ lname := "multiple", value := "" }] }) 3 == #[4, 6]
#guard labelsOf tree 10 == #[9] && answer tree 9 "c" == "10" && answer tree 2 "f" == "1" && answer tree 1 "e" == "2 3 10 13"
#guard displaySize tree 3 == 1 && natAttr " 12px" == some 12 && natAttr "x" == none

private def wrappedOptions : Dom :=
  { nodes := #[
      el "select" [] none [1, 10, 12, 14],
      el "div" [] (some 0) [2],
      el "optgroup" [("disabled", "")] (some 1) [3, 5],
      el "div" [] (some 2) [4],
      el "option" [] (some 3) [],
      el "optgroup" [] (some 2) [6],
      el "option" [("selected", "")] (some 5) [],
      el "option" [("selected", "")] (some 8) [],
      el "hr" [] (some 10) [7],
      el "option" [("selected", "")] (some 11) [],
      el "option" [] (some 0) [8],
      el "select" [] (some 12) [9],
      el "div" [] (some 0) [11],
      el "option" [("selected", "")] (some 14) [],
      el "datalist" [] (some 0) [13]] }

#guard optionList wrappedOptions 0 == #[4, 10]
#guard optionList wrappedOptions 11 == #[9]
#guard selectedOptions wrappedOptions 0 == #[10]
#guard [4, 6, 7, 9, 10, 13].map (optionSelect wrappedOptions) ==
  [some 0, none, none, some 11, some 0, none]
#guard optionDisabled wrappedOptions 4 && !optionDisabled wrappedOptions 7
#guard optionFallbackAfterClear (wrappedOptions.setNode 10 fun n => {n with checkedness := some false}) 10 == some 10
#guard optionFallbackAfterClear wrappedOptions 13 == none

/-- select(0)[option a(1), option b(2), option c(3)], each with the selectedness given. -/
private def three (a b c : Option Bool) (selAttrs : List (String × String) := []) : Dom :=
  { nodes := #[el "select" selAttrs none [1, 2, 3], el "option" [] (some 0) [] a,
      el "option" [] (some 0) [] b, el "option" [] (some 0) [] c] }

private def sels (d : Dom) : List Bool := [1, 2, 3].map (selectedness d)

-- the setting algorithm keeps the last selected option, and selects the first enabled one when none is
#guard sels (settingAlgorithm (three (some true) none (some true)) 0) == [false, false, true]
#guard sels (settingAlgorithm (three (some false) (some false) (some false)) 0) == [true, false, false]
-- display size 2: no default
#guard sels (settingAlgorithm (three (some false) (some false) (some false) [("size", "2")]) 0) == [false, false, false]
-- multiple removed: the first selected option stays
#guard sels (({ sels := #[0], multipleRemoved := some 0 } : SelectChange).after (three (some true) (some true) none)) ==
  [true, false, false]
-- an inserted selected option wins over a selected option after it
#guard sels (({ sels := #[0], inserted := #[1] } : SelectChange).after (three (some true) (some true) none)) ==
  [true, false, false]
-- the selected setter: true unselects the others; false falls back to the first enabled option
#guard sels (setSelectedIdl (three none none (some true)) 1 true) == [true, false, false]
#guard sels (setSelectedIdl (three none (some true) none) 2 false) == [true, false, false]
#guard optionDirty (setSelectedIdl (three none none none) 2 true) 2
-- materialize keeps what the parser gave (the first enabled option) before attributes change
#guard sels (materialize (three none none none) 0) == [true, false, false]
-- a selected attribute added to a clean option selects it; on a dirty option it does nothing
#guard sels (({ sels := #[0], selectedAttr := some 2 } : SelectChange).after
  ((three (some true) (some false) none).setNode 2 fun x => { x with attrs := #[{ lname := "selected", value := "" }] })) ==
  [false, true, false]
#guard sels (({ sels := #[0], selectedAttr := some 1 } : SelectChange).after
  (setSelectedIdl (three none none none) 1 true)) == [true, false, false]

-- "pick an option" is the selected setter with true (with multiple: the toggled value)
#guard sels (setSelectedIdl (three (some true) none none) 2 true) == [false, true, false]
-- keys: the next option, and the next whose label starts with the character
private def fruit : Dom :=
  { nodes := #[el "select" [] none [1, 2, 3], el "option" [] (some 0) [4], el "option" [] (some 0) [5],
      el "option" [] (some 0) [6], { type := .text, data := "apple", parent := some 1 },
      { type := .text, data := " Banana ", parent := some 2 }, { type := .text, data := "cherry", parent := some 3 }] }
#guard keyOption fruit 0 "b" == some 2 && keyOption fruit 0 "ArrowDown" == some 2 && keyOption fruit 0 "End" == some 3
#guard keyOption fruit 0 "a" == none && keyOption fruit 0 "ArrowUp" == none && keyOption fruit 0 "z" == none
#guard optionLabel fruit 2 == "Banana"

-- selectedcontent: select(0)[button(1)[selectedcontent(2)], option(3)["one"], option(4)["two"]]
private def withContent : Dom :=
  { nodes := #[el "select" [] none [1, 3, 4], el "button" [] (some 0) [2], el "selectedcontent" [] (some 1) [],
      el "option" [] (some 0) [5], el "option" [] (some 0) [6],
      { type := .text, data := "one", parent := some 3 }, { type := .text, data := "two", parent := some 4 }] }
#guard (initialSelectedContent withContent).descendantTextContent 2 == "one"
#guard (setSelectedIdl (initialSelectedContent withContent) 4 true).descendantTextContent 2 == "two"
-- an update that keeps the selected option replaces no node
#guard (let d := initialSelectedContent withContent; (updateSelectedContent d 0).size == d.size)
#guard selectedContentSelect withContent 2 == some 0
-- a list box of three rows 60 px high: y 30 is the second option
#guard answer (fruit.setNode 0 fun x => { x with attrs := #[{ lname := "size", value := "3" }] }) 0 "y30,60" == "2"
#guard answer fruit 0 "y30,60" == "" && answer fruit 0 "yx,60" == ""

end L4Factoidal.DOM.FormControls
