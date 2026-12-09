/-
L4Factoidal.DOM.Forms — the state of form controls and the activation behaviour that the
event dispatch algorithm needs (DOM §2.9 "dispatch" steps 5.4–5.13 and 11; HTML §4.10).

- Checkedness (HTML §4.10.5 "checkedness" and "dirty checkedness flag"): `Node.checkedness`
  is `none` while the flag is false (the checkedness is then whether the `checked` content
  attribute is present) and `some v` once script or a click changed it.
- The radio button group (HTML §4.10.5.1.15): radio inputs in the same tree, with the same
  form owner and the same non-empty name. Checking one unchecks the others.
- Which elements have activation behaviour (DOM §2.9 "activation behavior", HTML §4.6.4,
  §4.10.5, §4.10.6, §4.10.4, §4.11.1, §4.11.2) and the activation target of a dispatch.
- Disabled form controls (HTML §4.10.18.5), for `click()`.

The behaviours themselves fire events (`input`, `change`, `submit`, `reset`, `toggle`,
`hashchange`), so the page's script host runs them; the decisions are here.
-/
import L4Factoidal.DOM.Arena

namespace L4Factoidal.DOM.Forms
open L4Factoidal.DOM

def attr? (d : Dom) (k : NodeId) (name : String) : Option String :=
  ((d.get k).attrs.find? fun a => a.ns.isNone && a.lname == name).map (·.value)

def isHtml (d : Dom) (k : NodeId) (names : List String) : Bool :=
  let x := d.get k
  x.type == .element && x.ns == some htmlNS && names.contains x.lname

/-- The state of an `input`'s `type` attribute: its ASCII lowercase value when it is a
known keyword, else "text" (HTML §4.10.5). -/
def inputTypes : List String :=
  ["hidden", "text", "search", "tel", "url", "email", "password", "date", "month", "week",
   "time", "datetime-local", "number", "range", "color", "checkbox", "radio", "file",
   "submit", "image", "reset", "button"]

def inputType (d : Dom) (k : NodeId) : String :=
  let t := Dom.asciiLower ((attr? d k "type").getD "")
  if inputTypes.contains t then t else "text"

/-- The value mode of an `input` type state (HTML §4.10.5.1): what its `value` IDL attribute
reads and writes. -/
inductive ValueMode where
  /-- The element's value, kept apart from the `value` content attribute once set. -/
  | value
  /-- The `value` content attribute, or "" without one. -/
  | dflt
  /-- The `value` content attribute, or "on" without one. -/
  | dfltOn
  /-- The selected files' names: "" here, where no file is ever selected. -/
  | filename
  deriving DecidableEq, Repr, Inhabited

/-- The value mode of type state `t` (HTML §4.10.5.1.1 to §4.10.5.1.22). -/
def valueModeOf (t : String) : ValueMode :=
  if t == "hidden" || t == "submit" || t == "image" || t == "reset" || t == "button" then .dflt
  else if t == "checkbox" || t == "radio" then .dfltOn
  else if t == "file" then .filename
  else .value

/-- The value of `input` `k` by its value mode, before its type's value sanitization (the
page's `value` getter sanitizes it, `FormValidity.answer` "S"). -/
def inputValue (d : Dom) (k : NodeId) : String :=
  match valueModeOf (inputType d k) with
  | .value => match (d.get k).dirtyValue with
    | some v => v
    | none => (attr? d k "value").getD ""
  | .dflt => (attr? d k "value").getD ""
  | .dfltOn => (attr? d k "value").getD "on"
  | .filename => ""

/-- Kind: property. Says: an input in the value mode "value" whose dirty value flag is set
has that value, whatever its `value` attribute. -/
theorem inputValue_dirty (d : Dom) (k : NodeId) (v : String)
    (hm : valueModeOf (inputType d k) = .value) (hv : (d.get k).dirtyValue = some v) :
    inputValue d k = v := by
  simp [inputValue, hm, hv]

/-- Kind: property. Says: with the dirty value flag false, an input in the value mode
"value" has the value of its `value` attribute, "" without one. -/
theorem inputValue_clean (d : Dom) (k : NodeId)
    (hm : valueModeOf (inputType d k) = .value) (hv : (d.get k).dirtyValue = none) :
    inputValue d k = (attr? d k "value").getD "" := by
  simp [inputValue, hm, hv]

/-! ### The `textarea` raw value (HTML §4.10.11)

HTML §4.10.11: "The element has a raw value ... and a dirty value flag". "The children changed
steps for textarea elements must, if the element's dirty value flag is false, set the element's
raw value to its child text content." "The reset algorithm for textarea elements is to set the
user validity, dirty value flag, and raw value to false, false, and the value of the element's
child text content, respectively." The node's `dirtyValue` is the raw value while the dirty
value flag is set (`none`: the flag is false, so the raw value is the child text content, which
the children changed steps keep it equal to). Issue
https://github.com/danbri/factoidal-core/issues/1533. -/

/-- DOM §4.4 "child text content": the data of the node's Text node children, in tree order. -/
def childText (d : Dom) (k : NodeId) : String :=
  (d.get k).kids.foldl (fun acc c => let x := d.get c; if Dom.isTextNode x then acc ++ x.data else acc) ""

/-- HTML §4.10.11: the raw value of `textarea` `k`. -/
def textareaRawValue (d : Dom) (k : NodeId) : String :=
  match (d.get k).dirtyValue with
  | some v => v
  | none => childText d k

/-- HTML §4.10.11: "normalizing newlines": each U+000D U+000A pair, and each U+000D not
followed by U+000A, becomes U+000A. -/
def normalizeNewlines (s : String) : String :=
  (s.foldl (fun (acc : String × Bool) c =>
    if c == '\r' then (acc.1.push '\n', true)
    else if c == '\n' && acc.2 then (acc.1, false)
    else (acc.1.push c, false)) ("", false)).1

/-- HTML §4.10.11: "The API value is the value used in the value IDL attribute,
textLength IDL attribute, and by the maxlength and minlength content attributes. It is the
raw value with newlines normalized." -/
def textareaApiValue (d : Dom) (k : NodeId) : String := normalizeNewlines (textareaRawValue d k)

/-- Kind: property. Says: a `textarea` whose dirty value flag is set has the raw value a
script or the user gave it, whatever its children. -/
theorem textareaRawValue_dirty (d : Dom) (k : NodeId) (v : String) (h : (d.get k).dirtyValue = some v) :
    textareaRawValue d k = v := by simp [textareaRawValue, h]

/-- Kind: property. Says: with the dirty value flag false, a `textarea`'s raw value is its
child text content (the default value). -/
theorem textareaRawValue_clean (d : Dom) (k : NodeId) (h : (d.get k).dirtyValue = none) :
    textareaRawValue d k = childText d k := by simp [textareaRawValue, h]

#guard normalizeNewlines "a\r\nb\rc\nd\r" == "a\nb\nc\nd\n"
#guard normalizeNewlines "\r\r\n\n" == "\n\n\n"

/-- A `button`'s type: "submit" unless the attribute says "reset" or "button". -/
def buttonType (d : Dom) (k : NodeId) : String :=
  let t := Dom.asciiLower ((attr? d k "type").getD "")
  if t == "reset" || t == "button" || t == "submit" then t
  -- HTML §4.10.6: the missing and invalid value defaults are the Auto state, which is the
  -- Button state for a button with a `command` or `commandfor` attribute or with a `select`
  -- parent, else the Submit state (WPT the-button-element/button-type.html; issue
  -- https://github.com/danbri/factoidal-core/issues/1544)
  else if (attr? d k "command").isSome || (attr? d k "commandfor").isSome ||
      ((d.get k).parent.map fun p => isHtml d p ["select"]).getD false then "button"
  else "submit"

def checkedness (d : Dom) (k : NodeId) : Bool :=
  match (d.get k).checkedness with
  | some v => v
  | none => (attr? d k "checked").isSome

/-- The form owner: the nearest ancestor `form` element (the `form` attribute is not
read). -/
def formOwner (d : Dom) (k : NodeId) : Option NodeId := Id.run do
  let mut cur := (d.get k).parent
  for _ in [0:d.size + 1] do
    match cur with
    | none => return none
    | some p => if isHtml d p ["form"] then return some p else cur := (d.get p).parent
  return none

def isRadio (d : Dom) (k : NodeId) : Bool := isHtml d k ["input"] && inputType d k == "radio"

/-- The other members of `k`'s radio button group. -/
def radioGroup (d : Dom) (k : NodeId) : Array NodeId :=
  match attr? d k "name" with
  | none => #[]
  | some name =>
    if name.isEmpty || !isRadio d k then #[] else
    let owner := formOwner d k
    (d.treeOrder (d.root k)).filter fun j =>
      j != k && isRadio d j && attr? d j "name" == some name && formOwner d j == owner

/-- Set the checkedness (and the dirty flag); checking a radio button unchecks the rest
of its group. On an `option` this is the step of the `selectedIndex` and `value` setters (HTML
§4.10.7): the selectedness is set, and the dirtiness (`Node.dirtyValue.isSome` on an option,
`DOM.FormControls.optionDirty`) with it when `v` is true; the selectedness setting algorithm is
not run. -/
def setChecked (d : Dom) (k : NodeId) (v : Bool) : Dom :=
  let opt := isHtml d k ["option"] && v
  let d := d.setNode k fun x => { x with checkedness := some v, dirtyValue := if opt then some "" else x.dirtyValue }
  if v && isRadio d k then
    (radioGroup d k).foldl (fun d j => d.setNode j fun x => { x with checkedness := some false }) d
  else d

/-- The checked radio button of `k`'s group other than `k`, if any. -/
def checkedInGroup (d : Dom) (k : NodeId) : Option NodeId :=
  (radioGroup d k).find? (checkedness d ·)

/-- Element state bit 256, a form control's user validity (HTML §4.10.18.5), cleared: the
reset algorithm of each control sets user validity to false. -/
def clearUserValidity (states : Nat) : Nat := if states / 256 % 2 == 1 then states - 256 else states

#guard clearUserValidity 264 == 8 && clearUserValidity 136 == 136

/-- The reset algorithm of a form (HTML §4.10.22): its inputs lose the dirty checkedness
and dirty value flags (their value is again the `value` attribute), its textareas the dirty
value flag (their raw value is again the child text content, HTML §4.10.11), and the options of its
selects their dirtiness (the selectedness is again the `selected` attribute). -/
def resetForm (d : Dom) (form : NodeId) : Dom :=
  (d.treeOrder form false).foldl (fun d j =>
    if (isHtml d j ["input", "textarea"] && formOwner d j == some form) || isHtml d j ["option"] then
      d.setNode j fun x => { x with checkedness := none, dirtyValue := none, states := clearUserValidity x.states }
    else if isHtml d j ["select"] && formOwner d j == some form then
      d.setNode j fun x => { x with states := clearUserValidity x.states }
    else d) d

/-- The summary of its parent details (HTML §4.11.2): the first `summary` child of a
`details` element. -/
def isDetailsSummary (d : Dom) (k : NodeId) : Bool :=
  isHtml d k ["summary"] && match (d.get k).parent with
    | some p => isHtml d p ["details"] && ((d.get p).kids.find? fun c => isHtml d c ["summary"]) == some k
    | none => false

/-- An SVG `a` element that is a hyperlink (SVG 2 §16.2): it has an `href` attribute, in no
namespace or in the XLink namespace. -/
def isSvgLink (d : Dom) (k : NodeId) : Bool :=
  let x := d.get k
  x.type == .element && x.ns == some svgNS && x.lname == "a" &&
    x.attrs.any fun a => a.lname == "href" && (a.ns.isNone || a.ns == some "http://www.w3.org/1999/xlink")

/-- A MathML element that is a link: it has an `href` attribute in no namespace. MathML 3 §2.1.6
gives `href` to every MathML element; Chromium, WebKit and Gecko follow it on activation, and the
WPT `referrer-policy/*/mathml-a-tag` tests click a MathML `a`. -/
def isMathmlLink (d : Dom) (k : NodeId) : Bool :=
  let x := d.get k
  x.type == .element && x.ns == some "http://www.w3.org/1998/Math/MathML" &&
    x.attrs.any fun a => a.lname == "href" && a.ns.isNone

/-- An SVG or MathML link (the hyperlinks that are not HTML `a` or `area`). -/
def isForeignLink (d : Dom) (k : NodeId) : Bool := isSvgLink d k || isMathmlLink d k

/-- Elements with activation behaviour. -/
def hasActivationBehavior (d : Dom) (k : NodeId) : Bool :=
  (isHtml d k ["a", "area"] && (attr? d k "href").isSome) || isForeignLink d k ||
  isHtml d k ["button", "input", "label"] || isDetailsSummary d k

/-- The activation target of a `click` MouseEvent dispatched to `target` (DOM §2.9
steps 5.4 and 5.9.3): the target when it has activation behaviour, else, when the event
bubbles, its nearest inclusive ancestor that has. -/
def activationTarget (d : Dom) (target : NodeId) (bubbles : Bool) : Option NodeId := Id.run do
  if hasActivationBehavior d target then return some target
  if !bubbles then return none
  let mut cur := (d.get target).parent
  for _ in [0:d.size + 1] do
    match cur with
    | none => return none
    | some p => if hasActivationBehavior d p then return some p else cur := (d.get p).parent
  return none

/-- A form control that is disabled (HTML §4.10.18.5): `button`, `input`, `select`,
`textarea` with a `disabled` attribute or inside a disabled `fieldset` (not in its first
`legend`). -/
def disabledControl (d : Dom) (k : NodeId) : Bool := Id.run do
  if !isHtml d k ["button", "input", "select", "textarea"] then return false
  if (attr? d k "disabled").isSome then return true
  let mut child := k
  let mut cur := (d.get k).parent
  for _ in [0:d.size + 1] do
    match cur with
    | none => return false
    | some p =>
      if isHtml d p ["fieldset"] && (attr? d p "disabled").isSome then
        if ((d.get p).kids.find? fun c => isHtml d c ["legend"]) != some child then return true
      child := p
      cur := (d.get p).parent
  return false

/-- Labelable elements (HTML §4.10.2). -/
def labelable (d : Dom) (k : NodeId) : Bool :=
  isHtml d k ["button", "meter", "output", "progress", "select", "textarea"] ||
  (isHtml d k ["input"] && inputType d k != "hidden")

/-- A label's labeled control (HTML §4.10.4): the element its `for` names, when labelable,
else its first labelable descendant. -/
def labeledControl (d : Dom) (label : NodeId) : Option NodeId :=
  match attr? d label "for" with
  | some id =>
    -- an empty `for` names nothing (an ID is not the empty string)
    match (if id.isEmpty then none else d.getElementById (d.root label) id) with
    | some k => if labelable d k then some k else none
    | none => none
  | none => (d.treeOrder label false).find? (labelable d ·)

/-- Interactive content (HTML §3.2.5.2.7), for a label's activation behaviour. -/
def interactive (d : Dom) (k : NodeId) : Bool :=
  (isHtml d k ["a"] && (attr? d k "href").isSome) ||
  isHtml d k ["button", "details", "embed", "iframe", "label", "select", "textarea"] ||
  (isHtml d k ["input"] && inputType d k != "hidden") ||
  (isHtml d k ["audio", "video"] && (attr? d k "controls").isSome) ||
  (isHtml d k ["img", "object"] && (attr? d k "usemap").isSome)

/-- The control a click on `label` activates, for an event whose target is `target`:
nothing when the target is interactive content inside the label other than the label
itself (HTML §4.10.4). -/
def labelActivates (d : Dom) (label target : NodeId) : Option NodeId := Id.run do
  let mut cur := some target
  for _ in [0:d.size + 1] do
    match cur with
    | none => break
    | some p =>
      if p == label then break
      if interactive d p then return none
      cur := (d.get p).parent
  labeledControl d label

end L4Factoidal.DOM.Forms
