/-
Copyright (c) 2026 Dan Brickley. All rights reserved.
-/
import L4Factoidal.HTML.Dimension

/-!
# `window.open` (WHATWG HTML §7.2.2.1) and the new top-level traversable (§7.3.1.7)

The decisions of the "window open steps" that do not need the engine's state:

* "tokenize the features argument" (`tokenize`), with "normalize the feature name";
* "parse a boolean feature" (`parseBoolean`) and the `noopener` and `noreferrer` features
  (`Features`);
* "check if a popup window is requested" (`popupRequested`);
* the target name: `_self`, `_parent`, `_top`, `_blank`, or a name (`targetOf`);
* "the rules for choosing a navigable" for a new top-level traversable (`newAllowed`): the popup
  blocker, and "consume user activation" when the new navigable is made.

The host (`Hosts.Dom`, op 174; op 170 for a form with target `_blank`) makes the navigable and
reads and consumes the window's activation (`HTML.UserActivation`) as these functions say.
Issue: https://github.com/danbri/factoidal-core/issues/1538.

## The popup blocker

§7.3.1.7 step 8, first case: "If currentNavigable's active window does not have transient
activation and the user agent has been configured to not show popups (i.e., the user agent has a
"popup blocker" enabled)", then no navigable is chosen. Third case, step 1: when the user agent
makes a new top-level traversable, "Consume user activation of currentNavigable's active window".

The blocker is on unless the engine's start request turns it off (`allowPopups`). The WPT runner
turns it off, as the WPT configurations of Chrome (`--disable-popup-blocking`) and Firefox
(`dom.disable_open_during_load`) do. A page cannot turn it off.
-/

namespace L4Factoidal.HTML.WindowOpen

/-- ASCII lowercase (Infra §4.6). -/
def lowerAscii (s : String) : String := s.map fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- §7.2.2.1: "A code point is a window feature separator if it is ASCII whitespace, U+003D (=),
or U+002C (,)." -/
def isSep (c : Char) : Bool := Dimension.isWs c || c == '=' || c == ','

/-- §7.2.2.1 "normalize the feature name": the legacy names of `left`, `top`, `width`,
`height`. -/
def normalize (name : String) : String :=
  match name with
  | "screenx" => "left"
  | "screeny" => "top"
  | "innerwidth" => "width"
  | "innerheight" => "height"
  | n => n

/-- Set a key of an ordered map (Infra §5.2): a key that is there keeps its place. -/
def setFeature (m : List (String × String)) (k v : String) : List (String × String) :=
  if m.any (·.1 == k) then m.map fun p => if p.1 == k then (k, v) else p else m ++ [(k, v)]

/-- One feature of "tokenize the features argument", step 2, from `cs`: the name (normalized,
"" for none), the value, and the code points after them. -/
def oneFeature (cs : List Char) : String × String × List Char :=
  -- b. skip window feature separators; c. collect the name; d. lowercase; e. normalize
  let cs := cs.dropWhile isSep
  let name := normalize (lowerAscii (String.ofList (cs.takeWhile (!isSep ·))))
  let cs := cs.dropWhile (!isSep ·)
  -- f. skip separators until "=", but stop at "," or a code point that is not a separator
  let cs := cs.dropWhile fun c => isSep c && c != '=' && c != ','
  -- g. at a separator: skip separators up to ","; collect the value (lowercased)
  match cs with
  | c :: _ =>
    if isSep c then
      let cs := cs.dropWhile fun c => isSep c && c != ','
      (name, lowerAscii (String.ofList (cs.takeWhile (!isSep ·))), cs.dropWhile (!isSep ·))
    else (name, "", cs)
  | [] => (name, "", [])

/-- "tokenize the features argument", step 2, with at most `fuel` features. Each round takes at
least one code point of a non-empty input, so `fuel` = the input's length + 1 reads all of it. -/
def tokenizeLoop : Nat → List Char → List (String × String) → List (String × String)
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, cs, acc =>
    let (name, value, rest) := oneFeature cs
    tokenizeLoop fuel rest (if name.isEmpty then acc else setFeature acc name value)

/-- §7.2.2.1 "tokenize the features argument": an ordered map of names to values. -/
def tokenize (features : String) : List (String × String) :=
  tokenizeLoop (features.length + 1) features.toList []

/-- §7.2.2.1 "parse a boolean feature": "" , `yes` and `true` are true; else the rules for
parsing integers (§2.3.4.1), where an error is 0, and 0 is false. -/
def parseBoolean (value : String) : Bool :=
  if value.isEmpty || value == "yes" || value == "true" then true
  else (Dimension.parseInteger value).getD 0 != 0

/-- The boolean feature `k` of a tokenized map, or `d` when it is not there. -/
def boolFeature (m : List (String × String)) (k : String) (d : Bool) : Bool :=
  match m.find? (·.1 == k) with
  | some (_, v) => parseBoolean v
  | none => d

/-- §7.2.2.1 "check if a popup window is requested". -/
def popupRequested (m : List (String × String)) : Bool :=
  if m.isEmpty then false
  else if m.any (·.1 == "popup") then boolFeature m "popup" false
  else if !boolFeature m "location" false && !boolFeature m "toolbar" false then true
  else if !boolFeature m "menubar" false then true
  else if !boolFeature m "resizable" true then true
  else if !boolFeature m "scrollbars" false then true
  else if !boolFeature m "status" false then true
  else false

/-- The features that the window open steps read. -/
structure Features where
  noopener : Bool
  noreferrer : Bool
  popup : Bool
  deriving Repr, DecidableEq

/-- §7.2.2.1 "window open steps", steps 5 to 8: `noopener` and `noreferrer`; `noreferrer`
implies `noopener`. -/
def features (s : String) : Features :=
  let m := tokenize s
  let noreferrer := boolFeature m "noreferrer" false
  { noopener := noreferrer || boolFeature m "noopener" false, noreferrer, popup := popupRequested m }

/-- The navigable a target name asks for (§7.3.1.7). -/
inductive Target where
  | current | parent | top
  /-- the `i`th of the names given: a navigable of that target name -/
  | named (i : Nat)
  /-- a new top-level traversable -/
  | new
  deriving Repr, DecidableEq

/-- §7.2.2.1 step 4 ("" is `_blank`) and §7.3.1.7: `_self`, `_parent`, `_top` and `_blank` are
ASCII case-insensitive; another name is the first navigable whose target name is the same
(`names`), else a new one. -/
def targetOf (target : String) (names : List String) : Target :=
  let t := lowerAscii target
  if t == "" || t == "_blank" then .new
  else if t == "_self" then .current
  else if t == "_parent" then .parent
  else if t == "_top" then .top
  else match names.findIdx? (· == target) with
    | some i => .named i
    | none => .new

/-- §7.3.1.7 step 8: a new top-level traversable is made unless the window has no transient
activation and the popup blocker is on. When it is made, the window's activation is consumed. -/
def newAllowed (blocker active : Bool) : Bool := active || !blocker

/-- The target name of a new navigable (§7.3.1.7 step 8): none with `noopener` or for `_blank`. -/
def newName (target : String) (noopener : Bool) : String :=
  if noopener || lowerAscii target == "_blank" || target.isEmpty then "" else target

/-- The host's transport of a field that may hold U+0000 (a target name or a features string,
both any string): `%` is sent as `%25` and U+0000 as `%00`; this reads them back. -/
def unescapeLoop : List Char → List Char → List Char
  | '%' :: '2' :: '5' :: rest, acc => unescapeLoop rest ('%' :: acc)
  | '%' :: '0' :: '0' :: rest, acc => unescapeLoop rest ('\x00' :: acc)
  | c :: rest, acc => unescapeLoop rest (c :: acc)
  | [], acc => acc.reverse

def unescapeField (s : String) : String := String.ofList (unescapeLoop s.toList [])

/-! ## Theorems -/

/-- Kind: safety property (the popup blocker). Says: with the blocker on, no new navigable is
made for a window that has no transient activation. Does not say: what the activation is; that is
`HTML.UserActivation`, and page script cannot make it (`UserActivation.op_no_gain`). -/
theorem newAllowed_blocked (active : Bool) (h : active = false) : newAllowed true active = false := by
  simp [newAllowed, h]

/-- Kind: conformance (§7.2.2.1 step 8). Says: `noreferrer` implies `noopener`. -/
theorem noopener_of_noreferrer (s : String) (h : (features s).noreferrer = true) :
    (features s).noopener = true := by
  simp only [features] at *
  simp [h]

-- tokenize: the cases of WPT html/browsers/the-window-object/open-close/resources/
-- tokenization-noopener-noreferrer.js
#guard (features " noopener").noopener && (features "=noopener").noopener && (features ",,noopener").noopener
#guard (features ",=, noopener").noopener && (features "\n=noopener=").noopener && (features "\x0Cnoopener").noopener
#guard (features "NOOPENER").noopener && (features "NOopener").noopener && (features "noopener=YES").noopener
#guard (features "noopener\n =").noopener && (features "noopener  =,").noopener && (features "noopener foo").noopener
#guard (features "foo noopener=1").noopener && (features "foo=\x0Cbar\x0Cnoopener").noopener
#guard (features "noopener=  yes").noopener && (features "noopener==,").noopener && (features "noopener=,yes").noopener
#guard (features "noopener = \x0Cyes").noopener && (features "noopener=yes yes").noopener && (features "==noopener===").noopener
#guard (features "noopener=1.5").noopener && (features "noopener=-1").noopener && (features "noopener=12345").noopener
#guard !(features "noopener=0").noopener && !(features "noopener=0.5").noopener && !(features "noopener=error").noopener
#guard !(features "-noopener").noopener && !(features "NOOPENERRRR").noopener && !(features "no_opener").noopener
#guard !(features " no opener").noopener && !(features "no\nopener").noopener && !(features "no,opener").noopener
#guard !(features "\x00noopener").noopener && !(features "\x0Bnoopener").noopener && !(features "noopener\x00=yes").noopener
#guard !(features "foo=\x0Cnoopener").noopener
#guard (features "noreferrer").noopener && (features "noreferrer").noreferrer && !(features "noopener").noreferrer
#guard !(features "noreferrer=0").noopener
-- normalize, values, ordered map
#guard tokenize "ScreenX=10, innerHeight = 20,width=3,left=5" == [("left", "5"), ("height", "20"), ("width", "3")]
#guard tokenize "" == [] && tokenize ",,= \t" == []
-- popup
#guard !(features "").popup && (features "popup").popup && !(features "popup=0").popup
#guard (features "width=100").popup && !(features "location,toolbar,menubar,scrollbars,status").popup
#guard (features "location,toolbar,menubar,scrollbars,status,resizable=no").popup
#guard (features "toolbar,menubar,scrollbars,status").popup == false
-- target names
#guard targetOf "" [] == .new && targetOf "_BLANK" ["_blank"] == .new && targetOf "_Top" [] == .top
#guard targetOf "w" ["a", "w"] == .named 1 && targetOf "W" ["w"] == .new && targetOf "_parent" [] == .parent
#guard newName "w" false == "w" && newName "w" true == "" && newName "_Blank" false == ""
-- the blocker
#guard unescapeField "a%00b%2500%" == "a\x00b%00%" && (features (unescapeField "%00noopener")).noopener == false
#guard newAllowed true true && !newAllowed true false && newAllowed false false

end L4Factoidal.HTML.WindowOpen
