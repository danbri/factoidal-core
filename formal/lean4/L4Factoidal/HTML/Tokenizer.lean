/-
L4Factoidal.HTML.Tokenizer — the tokenizer of the WHATWG HTML Living Standard,
§13.2.5 "Tokenization", and the input stream preprocessing of §13.2.3.5.

The tokenizer is a state machine written as a function `step` that makes one
transition; `Tok.pull` runs `step` until a token is queued. Both are loops
bounded by the length of the remaining input (fuel), not recursion over
characters. The tree builder (`HTML/TreeBuilder.lean`) calls `pull` and may
change `Tok.st` between tokens, as the standard requires for `title`,
`textarea`, `style`, `script`, `plaintext` and the other raw text elements.

Specification: HTML Living Standard, whatwg/html commit `93967771` (26 October
2026). Every state of §13.2.5 is implemented, the processing instruction
states of whatwg/html `320c05f` included: data, RCDATA, RAWTEXT, script data,
PLAINTEXT, tag open, end tag open, tag name, the RCDATA / RAWTEXT / script data
less-than sign, end tag open and end tag name states (one shared set of three
states, parameterised by `Tok.back`), the script data escaped and double escaped
states, the attribute states, self-closing start tag, bogus comment, markup
declaration open, the comment states with the comment less-than sign states,
the 16 DOCTYPE states, CDATA section (when the tree builder reports foreign
content), the processing instruction states, and the character reference
states (see `HTML/Entities.lean`).

Tests: html5lib-tests `tokenizer/` (`tests/html5lib/run.sh`): 7043 pass, 0 fail
(out of 7043) with tokens and error codes compared; the cases counted apart are
listed in `tests/html5lib/expected-failures.txt` with their issues.
-/

import L4Factoidal.HTML.Entities

namespace L4Factoidal.HTML

inductive Token where
  | doctype (name : Option String) (pub : Option String) (sys : Option String) (forceQuirks : Bool)
  | startTag (name : String) (attrs : List (String × String)) (selfClosing : Bool)
  | endTag (name : String)
  | comment (data : String)
  /-- A processing instruction token (§13.2.5, the processing instruction states). -/
  | pi (target : String) (data : String)
  | char (c : Char)
  | eof
deriving Inhabited

inductive TS where
  | data | rcdata | rawtext | scriptData | plaintext
  | tagOpen | endTagOpen | tagName
  | rawLt | rawEndOpen | rawEndName
  | beforeAttrName | attrName | afterAttrName | beforeAttrValue
  | attrValueDq | attrValueSq | attrValueUnq | afterAttrValueQuoted | selfClosingStart
  | bogusComment | markupDecl | commentStart | commentStartDash | comment
  | commentEndDash | commentEnd | commentEndBang
  | commentLt | commentLtBang | commentLtBangDash | commentLtBangDashDash
  | doctype | beforeDName | dName | afterDName | afterDPubKw | beforeDPub | dPubDq | dPubSq | afterDPub
  | betweenDPubSys | afterDSysKw | beforeDSys | dSysDq | dSysSq | afterDSys | bogusDoctype
  | cdata
  | piOpen | piTarget | afterPiTarget | piData | piQuestion
  | escStart | escStartDash | esc | escDash | escDashDash | escLt
  | dblEscStart | dblEsc | dblEscDash | dblEscDashDash | dblEscLt | dblEscEnd
deriving BEq, Inhabited

structure Tok where
  inp : Array Char
  pos : Nat := 0
  st : TS := .data
  /-- The state a raw text end tag state returns to. -/
  back : TS := .data
  out : List Token := []
  isEnd : Bool := false
  tagName : String := ""
  attrs : Array (String × String) := #[]
  /-- The names in `attrs`, once `attrs` has `attrSeenFrom` entries. -/
  attrSeen : Std.HashMap String Unit := {}
  hasCur : Bool := false
  curName : String := ""
  curVal : String := ""
  selfClose : Bool := false
  buf : String := ""
  tmp : String := ""
  lastStart : String := ""
  /-- The current DOCTYPE token: name, public and system identifiers, force-quirks flag. -/
  dName : Option String := none
  dPub : Option String := none
  dSys : Option String := none
  dFq : Bool := false
  /-- Set by the tree builder: the adjusted current node is not in the HTML namespace. -/
  foreign : Bool := false
  errs : Array String := #[]
deriving Inhabited

/-! ## Input stream preprocessing (§13.2.3.5) -/

/-- Newline normalisation of the input stream (§13.2.3.5): each CR LF pair and each
lone CR becomes one LF. Structural recursion; `normalizeNewlinesTR` (an accumulator)
is the compiled form. `HTML/XmlAgreement.lean` proves this equals XML 1.0 §2.11
end-of-line handling (`XML.normalizeLineEndings`). -/
def normalizeNewlinesList : List Char → List Char
  | '\r' :: '\n' :: rest => '\n' :: normalizeNewlinesList rest
  | '\r' :: rest => '\n' :: normalizeNewlinesList rest
  | c :: rest => c :: normalizeNewlinesList rest
  | [] => []

def normalizeNewlinesTR : List Char → List Char → List Char
  | '\r' :: '\n' :: rest, acc => normalizeNewlinesTR rest ('\n' :: acc)
  | '\r' :: rest, acc => normalizeNewlinesTR rest ('\n' :: acc)
  | c :: rest, acc => normalizeNewlinesTR rest (c :: acc)
  | [], acc => acc.reverse

theorem normalizeNewlinesTR_eq (cs : List Char) : ∀ (acc : List Char),
    normalizeNewlinesTR cs acc = acc.reverse ++ normalizeNewlinesList cs := by
  fun_induction normalizeNewlinesList cs with
  | case1 rest ih => intro acc; simp [normalizeNewlinesTR, ih]
  | case2 rest h ih => intro acc; simp [normalizeNewlinesTR, ih]
  | case3 c rest h1 h2 ih => intro acc; simp [normalizeNewlinesTR, ih]
  | case4 => intro acc; simp [normalizeNewlinesTR]

def normalizeNewlinesImpl (cs : List Char) : List Char := normalizeNewlinesTR cs []

@[csimp] theorem normalizeNewlinesList_eq_impl : @normalizeNewlinesList = @normalizeNewlinesImpl := by
  funext cs
  show _ = normalizeNewlinesTR cs []
  simp [normalizeNewlinesTR_eq]

/-- The preprocessed input stream as an array. -/
def normalizeNewlines (s : String) : Array Char := (normalizeNewlinesList s.toList).toArray

/-- One character of `normalizeNewlinesFast`. The flag says that the last
character was CR, so an LF now is the second half of a CR LF pair. -/
def normalizeStep (st : Array Char × Bool) (c : Char) : Array Char × Bool :=
  if c == '\r' then (st.1.push '\n', true)
  else if c == '\n' && st.2 then (st.1, false)
  else (st.1.push c, false)

/-- `normalizeNewlines` in one pass over the string into an array of its final
size: no list of characters, which costs three words per character. -/
def normalizeNewlinesFast (s : String) : Array Char :=
  (s.foldl normalizeStep (Array.emptyWithCapacity s.utf8ByteSize, false)).1

/-- The list without a first LF. -/
def dropLF : List Char → List Char
  | '\n' :: r => r
  | cs => cs

theorem normalizeStep_foldl (cs : List Char) : ∀ (acc : Array Char) (cr : Bool),
    (cs.foldl normalizeStep (acc, cr)).1 =
      acc ++ (normalizeNewlinesList (if cr then dropLF cs else cs)).toArray := by
  induction cs with
  | nil => intro acc cr; cases cr <;> simp [dropLF, normalizeNewlinesList]
  | cons c rest ih =>
    intro acc cr
    by_cases hr : c = '\r'
    · subst hr
      have hstep : normalizeStep (acc, cr) '\r' = (acc.push '\n', true) := by simp [normalizeStep]
      have hne : ('\r' : Char) ≠ '\n' := by decide
      have hnorm : normalizeNewlinesList ('\r' :: rest) = '\n' :: normalizeNewlinesList (dropLF rest) := by
        cases rest with
        | nil => simp [normalizeNewlinesList, dropLF]
        | cons d r =>
          by_cases hd : d = '\n'
          · subst hd; simp [normalizeNewlinesList, dropLF]
          · have : dropLF (d :: r) = d :: r := by simp [dropLF, hd]
            rw [this]; simp [normalizeNewlinesList, hd]
      cases cr <;> simp [List.foldl_cons, hstep, ih, dropLF, hnorm, hne]
    · by_cases hn : c = '\n'
      · subst hn
        cases cr
        · have hstep : normalizeStep (acc, false) '\n' = (acc.push '\n', false) := by simp [normalizeStep]
          simp [List.foldl_cons, hstep, ih, normalizeNewlinesList]
        · have hstep : normalizeStep (acc, true) '\n' = (acc, false) := by simp [normalizeStep]
          simp [List.foldl_cons, hstep, ih, dropLF]
      · have hstep : normalizeStep (acc, cr) c = (acc.push c, false) := by simp [normalizeStep, hr, hn]
        have hd : dropLF (c :: rest) = c :: rest := by simp [dropLF, hn]
        have hl : normalizeNewlinesList (c :: rest) = c :: normalizeNewlinesList rest := by
          simp [normalizeNewlinesList, hr]
        cases cr <;> simp [List.foldl_cons, hstep, ih, hd, hl]

@[csimp] theorem normalizeNewlines_eq_fast : @normalizeNewlines = @normalizeNewlinesFast := by
  funext s
  have h := normalizeStep_foldl s.toList #[] false
  simp only [Bool.false_eq_true, if_false, Array.empty_append] at h
  simp [normalizeNewlines, normalizeNewlinesFast, String.foldl_eq_foldl_toList, h]

/-- Parse errors of the input stream: control characters and noncharacters. -/
def inputErrors (inp : Array Char) : Array String := Id.run do
  let mut errs : Array String := #[]
  for c in inp do
    let n := c.toNat
    if isNonCharacter n then errs := errs.push "noncharacter-in-input-stream"
    else if isControlCp n && n != 0 && n != 0x0D then
      if !(n == 0x09 || n == 0x0A || n == 0x0C) then errs := errs.push "control-character-in-input-stream"
  return errs

/-! ## Helpers -/

def isWs (c : Char) : Bool := c == '\t' || c == '\n' || c == '\x0C' || c == ' '
def isAsciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isAsciiAlnum (c : Char) : Bool := isAsciiAlpha c || ('0' ≤ c && c ≤ '9')
def lowerAscii (c : Char) : Char := if isAsciiUpper c then Char.ofNat (c.toNat + 32) else c
def lowerStr (s : String) : String := String.ofList (s.toList.map lowerAscii)

def Tok.emit (t : Tok) (x : Token) : Tok := { t with out := t.out ++ [x] }
def Tok.err (t : Tok) (e : String) : Tok := { t with errs := t.errs.push e }
def Tok.emitStr (t : Tok) (s : String) : Tok := s.toList.foldl (fun t c => t.emit (.char c)) t
def Tok.adv (t : Tok) : Tok := { t with pos := t.pos + 1 }
def Tok.to (t : Tok) (s : TS) : Tok := { t with st := s }

def Tok.newTag (t : Tok) (isEnd : Bool) : Tok :=
  { t with isEnd, tagName := "", attrs := #[], attrSeen := {}, hasCur := false, curName := "", curVal := "",
           selfClose := false }

/-- From this many attributes, a tag finds a duplicate name by hash: a linear
search per attribute makes a tag with n attributes cost n² comparisons. -/
def attrSeenFrom : Nat := 16

def Tok.finishAttr (t : Tok) : Tok :=
  if !t.hasCur then t
  else if (if t.attrs.size < attrSeenFrom then t.attrs.any (fun a => a.1 == t.curName)
           else t.attrSeen.contains t.curName) then
    { t with hasCur := false, curName := "", curVal := "", errs := t.errs.push "duplicate-attribute" }
  else
    let attrs := t.attrs.push (t.curName, t.curVal)
    let seen := t.attrSeen
    let t := { t with attrSeen := {} }
    let seen :=
      if attrs.size < attrSeenFrom then seen
      else if attrs.size == attrSeenFrom then attrs.foldl (fun m a => m.insert a.1 ()) seen
      else seen.insert t.curName ()
    { t with hasCur := false, curName := "", curVal := "", attrs, attrSeen := seen }

def Tok.newAttr (t : Tok) : Tok :=
  let t := t.finishAttr
  { t with hasCur := true, curName := "", curVal := "" }

def Tok.emitTag (t : Tok) : Tok :=
  let t := t.finishAttr
  if t.isEnd then
    let t := if t.attrs.size > 0 then t.err "end-tag-with-attributes" else t
    let t := if t.selfClose then t.err "end-tag-with-trailing-solidus" else t
    { t.emit (.endTag t.tagName) with st := .data }
  else
    { t.emit (.startTag t.tagName t.attrs.toList t.selfClose) with st := .data, lastStart := t.tagName }

def startsWithAt (inp : Array Char) (p : Nat) (s : String) (ci : Bool) : Bool :=
  let cs := s.toList
  (cs.zipIdx).all (fun (c, k) =>
    match inp[p + k]? with
    | some d => if ci then lowerAscii d == lowerAscii c else d == c
    | none => false)

/-! ## Character references -/

def digitVal (c : Char) (hex : Bool) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if hex && 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if hex && 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def readDigitsGo (inp : Array Char) (hex : Bool) : Nat → Nat → Nat → Nat × Nat
  | 0, i, v => (v, i)
  | f + 1, i, v =>
    match inp[i]? with
    | some c =>
      match digitVal c hex with
      | some d => readDigitsGo inp hex f (i + 1) (min (v * (if hex then 16 else 10) + d) 0x110000)
      | none => (v, i)
    | none => (v, i)

def alnumEndGo (inp : Array Char) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => match inp[i]? with
    | some c => if isAsciiAlnum c then alnumEndGo inp f (i + 1) else i
    | none => i

/-- The longest prefix of `run` that is a name allowed without a semicolon. -/
def legacyPrefix (run : String) : Option String :=
  let cs := run.toList
  let rec go : Nat → Option String
    | 0 => none
    | k + 1 =>
      let pre := String.ofList (cs.take (k + 1))
      if legacyNames.contains pre then some pre else go k
  go cs.length

def cpStr (n : Nat) : String := String.singleton (Char.ofNat n)

/-- A character reference whose `&` is at `p - 1`: the text to emit, the new position and the
    error codes (§13.2.5.72 to §13.2.5.80). -/
def charRef (inp : Array Char) (p : Nat) (inAttr : Bool) : String × Nat × List String :=
  match inp[p]? with
  | some '#' =>
    let hex := (inp[p + 1]? == some 'x' || inp[p + 1]? == some 'X')
    let ds := if hex then p + 2 else p + 1
    let (n, e) := readDigitsGo inp hex (inp.size - ds) ds 0
    if e == ds then
      (String.ofList (inp.extract (p - 1) ds).toList, ds, ["absence-of-digits-in-numeric-character-reference"])
    else
      let (c, errs) := numericRef n
      if inp[e]? == some ';' then (String.singleton c, e + 1, errs)
      else (String.singleton c, e, "missing-semicolon-after-character-reference" :: errs)
  | some c =>
    if isAsciiAlnum c then
      let e := alnumEndGo inp (inp.size - p) p
      let run := String.ofList (inp.extract p e).toList
      let semi := inp[e]? == some ';'
      match (if semi then namedRef? run else none) with
      | some str => (str, e + 1, [])
      | none =>
        match legacyPrefix run with
        | some k =>
          let after := inp[p + k.length]?
          if inAttr && (after == some '=' || (after.map isAsciiAlnum).getD false) then ("&", p, [])
          else
            match namedRef? k with
            | some str => (str, p + k.length, ["missing-semicolon-after-character-reference"])
            | none => ("&", p, [])
        | none => ("&", p, if semi then ["unknown-named-character-reference"] else [])
    else ("&", p, [])
  | none => ("&", p, [])

/-! ## The state machine -/

def Tok.errs' (t : Tok) (es : List String) : Tok := es.foldl (fun t e => t.err e) t

/-- Emit the current DOCTYPE token and switch to the data state. -/
def Tok.emitDoctype (t : Tok) : Tok := { t.emit (.doctype t.dName t.dPub t.dSys t.dFq) with st := .data }

/-- EOF in a DOCTYPE state: force-quirks on, emit the token and an end-of-file token. -/
def Tok.eofDoctype (t : Tok) : Tok := ({ t.err "eof-in-doctype" with dFq := true }.emitDoctype).emit .eof

/-- Append to the name, public or system identifier of the current DOCTYPE token. -/
def appendOpt (o : Option String) (c : Char) : Option String := some ((o.getD "").push c)

/-- One transition of the tokenizer. -/
def Tok.step (t : Tok) : Tok :=
  let c? := t.inp[t.pos]?
  match t.st with
  | .data =>
    match c? with
    | none => t.emit .eof
    | some '&' =>
      let (s, p, es) := charRef t.inp (t.pos + 1) false
      { (t.errs' es).emitStr s with pos := p }
    | some '<' => { t.adv with st := .tagOpen }
    | some '\x00' => (t.err "unexpected-null-character").adv.emit (.char '\x00')
    | some c => t.adv.emit (.char c)
  | .rcdata =>
    match c? with
    | none => t.emit .eof
    | some '&' =>
      let (s, p, es) := charRef t.inp (t.pos + 1) false
      { (t.errs' es).emitStr s with pos := p }
    | some '<' => { t.adv with st := .rawLt, back := .rcdata }
    | some '\x00' => (t.err "unexpected-null-character").adv.emit (.char '�')
    | some c => t.adv.emit (.char c)
  | .rawtext =>
    match c? with
    | none => t.emit .eof
    | some '<' => { t.adv with st := .rawLt, back := .rawtext }
    | some '\x00' => (t.err "unexpected-null-character").adv.emit (.char '�')
    | some c => t.adv.emit (.char c)
  | .scriptData =>
    match c? with
    | none => t.emit .eof
    | some '<' => { t.adv with st := .rawLt, back := .scriptData }
    | some '\x00' => (t.err "unexpected-null-character").adv.emit (.char '�')
    | some c => t.adv.emit (.char c)
  | .plaintext =>
    match c? with
    | none => t.emit .eof
    | some '\x00' => (t.err "unexpected-null-character").adv.emit (.char '�')
    | some c => t.adv.emit (.char c)
  | .tagOpen =>
    match c? with
    | some '!' => { t.adv with st := .markupDecl }
    | some '/' => { t.adv with st := .endTagOpen }
    | some '?' => { t.adv with st := .piOpen, tmp := "" }
    | some c =>
      if isAsciiAlpha c then (t.newTag false).to .tagName
      else ((t.err "invalid-first-character-of-tag-name").emit (.char '<')).to .data
    | none => ((t.err "eof-before-tag-name").emit (.char '<')).emit .eof
  | .endTagOpen =>
    match c? with
    | some '>' => { (t.err "missing-end-tag-name").adv with st := .data }
    | some c =>
      if isAsciiAlpha c then (t.newTag true).to .tagName
      else { (t.err "invalid-first-character-of-tag-name").to .bogusComment with buf := "" }
    | none => (((t.err "eof-before-tag-name").emit (.char '<')).emit (.char '/')).emit .eof
  | .tagName =>
    match c? with
    | none => (t.err "eof-in-tag").emit .eof
    | some c =>
      if isWs c then t.adv.to .beforeAttrName
      else if c == '/' then t.adv.to .selfClosingStart
      else if c == '>' then t.adv.emitTag
      else if c == '\x00' then { (t.err "unexpected-null-character").adv with tagName := t.tagName.push '�' }
      else { t.adv with tagName := t.tagName.push (lowerAscii c) }
  | .rawLt =>
    match c? with
    | some '/' => { t.adv with st := .rawEndOpen, tmp := "" }
    | some '!' =>
      if t.back == .scriptData then ((t.adv.emit (.char '<')).emit (.char '!')).to .escStart
      else (t.emit (.char '<')).to t.back
    | _ => (t.emit (.char '<')).to t.back
  -- the script data escaped and double escaped states (§13.2.5.20 to §13.2.5.31);
  -- the escaped end tag open and end tag name states are `rawEndOpen` and
  -- `rawEndName` with `back := .esc`
  | .escStart =>
    match c? with
    | some '-' => (t.adv.emit (.char '-')).to .escStartDash
    | _ => t.to .scriptData
  | .escStartDash =>
    match c? with
    | some '-' => (t.adv.emit (.char '-')).to .escDashDash
    | _ => t.to .scriptData
  | .esc | .escDash | .escDashDash =>
    match c? with
    | none => (t.err "eof-in-script-html-comment-like-text").emit .eof
    | some '-' =>
      (t.adv.emit (.char '-')).to (if t.st == .esc then .escDash else .escDashDash)
    | some '<' => t.adv.to .escLt
    | some '>' =>
      if t.st == .escDashDash then (t.adv.emit (.char '>')).to .scriptData
      else (t.adv.emit (.char '>')).to .esc
    | some '\x00' => ((t.err "unexpected-null-character").adv.emit (.char '�')).to .esc
    | some c => (t.adv.emit (.char c)).to .esc
  | .escLt =>
    match c? with
    | some '/' => { t.adv with st := .rawEndOpen, back := .esc, tmp := "" }
    | some c =>
      if isAsciiAlpha c then { (t.emit (.char '<')) with st := .dblEscStart, tmp := "" }
      else (t.emit (.char '<')).to .esc
    | none => (t.emit (.char '<')).to .esc
  | .dblEscStart | .dblEscEnd =>
    let isStart := t.st == .dblEscStart
    match c? with
    | some c =>
      if isWs c || c == '/' || c == '>' then
        let nx := if t.tmp == "script" then (if isStart then TS.dblEsc else .esc)
          else (if isStart then .esc else .dblEsc)
        (t.adv.emit (.char c)).to nx
      else if isAsciiAlpha c then { t.adv.emit (.char c) with tmp := t.tmp.push (lowerAscii c) }
      else t.to (if isStart then .esc else .dblEsc)
    | none => t.to (if isStart then .esc else .dblEsc)
  | .dblEsc | .dblEscDash | .dblEscDashDash =>
    match c? with
    | none => (t.err "eof-in-script-html-comment-like-text").emit .eof
    | some '-' =>
      (t.adv.emit (.char '-')).to (if t.st == .dblEsc then .dblEscDash else .dblEscDashDash)
    | some '<' => (t.adv.emit (.char '<')).to .dblEscLt
    | some '>' =>
      if t.st == .dblEscDashDash then (t.adv.emit (.char '>')).to .scriptData
      else (t.adv.emit (.char '>')).to .dblEsc
    | some '\x00' => ((t.err "unexpected-null-character").adv.emit (.char '�')).to .dblEsc
    | some c => (t.adv.emit (.char c)).to .dblEsc
  | .dblEscLt =>
    match c? with
    | some '/' => { (t.adv.emit (.char '/')) with st := .dblEscEnd, tmp := "" }
    | _ => t.to .dblEsc
  | .rawEndOpen =>
    match c? with
    | some c =>
      if isAsciiAlpha c then (t.newTag true).to .rawEndName
      else ((t.emit (.char '<')).emit (.char '/')).to t.back
    | none => ((t.emit (.char '<')).emit (.char '/')).to t.back
  | .rawEndName =>
    let appropriate := t.tagName == t.lastStart
    let anything : Tok := (((t.emit (.char '<')).emit (.char '/')).emitStr t.tmp).to t.back
    match c? with
    | some c =>
      if isWs c && appropriate then t.adv.to .beforeAttrName
      else if c == '/' && appropriate then t.adv.to .selfClosingStart
      else if c == '>' && appropriate then t.adv.emitTag
      else if isAsciiAlpha c then { t.adv with tagName := t.tagName.push (lowerAscii c), tmp := t.tmp.push c }
      else anything
    | none => anything
  | .beforeAttrName =>
    match c? with
    | some c =>
      if isWs c then t.adv
      else if c == '/' || c == '>' then t.to .afterAttrName
      else if c == '=' then
        let t := (t.err "unexpected-equals-sign-before-attribute-name").newAttr
        { t.adv with st := .attrName, curName := "=" }
      else t.newAttr.to .attrName
    | none => t.to .afterAttrName
  | .attrName =>
    match c? with
    | some c =>
      if isWs c || c == '/' || c == '>' then t.to .afterAttrName
      else if c == '=' then t.adv.to .beforeAttrValue
      else if c == '\x00' then { (t.err "unexpected-null-character").adv with curName := t.curName.push '�' }
      else if c == '"' || c == '\'' || c == '<' then
        { (t.err "unexpected-character-in-attribute-name").adv with curName := t.curName.push c }
      else { t.adv with curName := t.curName.push (lowerAscii c) }
    | none => t.to .afterAttrName
  | .afterAttrName =>
    match c? with
    | some c =>
      if isWs c then t.adv
      else if c == '/' then t.adv.to .selfClosingStart
      else if c == '=' then t.adv.to .beforeAttrValue
      else if c == '>' then t.adv.emitTag
      else t.newAttr.to .attrName
    | none => (t.err "eof-in-tag").emit .eof
  | .beforeAttrValue =>
    match c? with
    | some c =>
      if isWs c then t.adv
      else if c == '"' then t.adv.to .attrValueDq
      else if c == '\'' then t.adv.to .attrValueSq
      else if c == '>' then (t.err "missing-attribute-value").adv.emitTag
      else t.to .attrValueUnq
    | none => t.to .attrValueUnq
  | .attrValueDq | .attrValueSq =>
    let q := if t.st == .attrValueDq then '"' else '\''
    match c? with
    | none => (t.err "eof-in-tag").emit .eof
    | some c =>
      if c == q then t.adv.to .afterAttrValueQuoted
      else if c == '&' then
        let (s, p, es) := charRef t.inp (t.pos + 1) true
        { (t.errs' es) with curVal := t.curVal ++ s, pos := p }
      else if c == '\x00' then { (t.err "unexpected-null-character").adv with curVal := t.curVal.push '�' }
      else { t.adv with curVal := t.curVal.push c }
  | .attrValueUnq =>
    match c? with
    | none => (t.err "eof-in-tag").emit .eof
    | some c =>
      if isWs c then t.adv.to .beforeAttrName
      else if c == '&' then
        let (s, p, es) := charRef t.inp (t.pos + 1) true
        { (t.errs' es) with curVal := t.curVal ++ s, pos := p }
      else if c == '>' then t.adv.emitTag
      else if c == '\x00' then { (t.err "unexpected-null-character").adv with curVal := t.curVal.push '�' }
      else if c == '"' || c == '\'' || c == '<' || c == '=' || c == '`' then
        { (t.err "unexpected-character-in-unquoted-attribute-value").adv with curVal := t.curVal.push c }
      else { t.adv with curVal := t.curVal.push c }
  | .afterAttrValueQuoted =>
    match c? with
    | none => (t.err "eof-in-tag").emit .eof
    | some c =>
      if isWs c then t.adv.to .beforeAttrName
      else if c == '/' then t.adv.to .selfClosingStart
      else if c == '>' then t.adv.emitTag
      else (t.err "missing-whitespace-between-attributes").to .beforeAttrName
  | .selfClosingStart =>
    match c? with
    | none => (t.err "eof-in-tag").emit .eof
    | some '>' => { t.adv with selfClose := true }.emitTag
    | some _ => (t.err "unexpected-solidus-in-tag").to .beforeAttrName
  | .bogusComment =>
    match c? with
    | none => ({ t.emit (.comment t.buf) with buf := "" }).emit .eof
    | some '>' => { t.adv.emit (.comment t.buf) with st := .data, buf := "" }
    | some '\x00' => { (t.err "unexpected-null-character").adv with buf := t.buf.push '�' }
    | some c => { t.adv with buf := t.buf.push c }
  | .markupDecl =>
    if startsWithAt t.inp t.pos "--" false then { t with pos := t.pos + 2, st := .commentStart, buf := "" }
    else if startsWithAt t.inp t.pos "doctype" true then { t with pos := t.pos + 7, st := .doctype }
    else if startsWithAt t.inp t.pos "[CDATA[" false then
      if t.foreign then { t with pos := t.pos + 7, st := .cdata }
      else { (t.err "cdata-in-html-content") with pos := t.pos + 7, st := .bogusComment, buf := "[CDATA[" }
    else { (t.err "incorrectly-opened-comment") with st := .bogusComment, buf := "" }
  | .commentStart =>
    match c? with
    | some '-' => t.adv.to .commentStartDash
    | some '>' => { (t.err "abrupt-closing-of-empty-comment").adv.emit (.comment t.buf) with st := .data, buf := "" }
    | _ => t.to .comment
  | .commentStartDash =>
    match c? with
    | some '-' => t.adv.to .commentEnd
    | some '>' => { (t.err "abrupt-closing-of-empty-comment").adv.emit (.comment t.buf) with st := .data, buf := "" }
    | none => (({ t.err "eof-in-comment" with }).emit (.comment t.buf)).emit .eof
    | some _ => { t with buf := t.buf.push '-', st := .comment }
  | .comment =>
    match c? with
    | none => ((t.err "eof-in-comment").emit (.comment t.buf)).emit .eof
    | some '-' => t.adv.to .commentEndDash
    | some '<' => { t.adv with buf := t.buf.push '<', st := .commentLt }
    | some '\x00' => { (t.err "unexpected-null-character").adv with buf := t.buf.push '�' }
    | some c => { t.adv with buf := t.buf.push c }
  -- the comment less-than sign states (§13.2.5.46 to §13.2.5.49)
  | .commentLt =>
    match c? with
    | some '!' => { t.adv with buf := t.buf.push '!', st := .commentLtBang }
    | some '<' => { t.adv with buf := t.buf.push '<' }
    | _ => t.to .comment
  | .commentLtBang =>
    match c? with
    | some '-' => t.adv.to .commentLtBangDash
    | _ => t.to .comment
  | .commentLtBangDash =>
    match c? with
    | some '-' => t.adv.to .commentLtBangDashDash
    | _ => t.to .commentEndDash
  | .commentLtBangDashDash =>
    match c? with
    | some '>' | none => t.to .commentEnd
    | some _ => (t.err "nested-comment").to .commentEnd
  | .commentEndDash =>
    match c? with
    | some '-' => t.adv.to .commentEnd
    | none => ((t.err "eof-in-comment").emit (.comment t.buf)).emit .eof
    | some _ => { t with buf := t.buf.push '-', st := .comment }
  | .commentEnd =>
    match c? with
    | some '>' => { t.adv.emit (.comment t.buf) with st := .data, buf := "" }
    | some '!' => t.adv.to .commentEndBang
    | some '-' => { t.adv with buf := t.buf.push '-' }
    | none => ((t.err "eof-in-comment").emit (.comment t.buf)).emit .eof
    | some _ => { t with buf := t.buf ++ "--", st := .comment }
  | .commentEndBang =>
    match c? with
    | some '-' => { t.adv with buf := t.buf ++ "--!", st := .commentEndDash }
    | some '>' => { (t.err "incorrectly-closed-comment").adv.emit (.comment t.buf) with st := .data, buf := "" }
    | none => ((t.err "eof-in-comment").emit (.comment t.buf)).emit .eof
    | some _ => { t with buf := t.buf ++ "--!", st := .comment }
  -- the DOCTYPE states (§13.2.5.53 to §13.2.5.68)
  | .doctype =>
    match c? with
    | none => ({ t with dName := none, dPub := none, dSys := none, dFq := false }).eofDoctype
    | some c =>
      let t := { t with dName := none, dPub := none, dSys := none, dFq := false }
      if isWs c then t.adv.to .beforeDName
      else if c == '>' then t.to .beforeDName
      else (t.err "missing-whitespace-before-doctype-name").to .beforeDName
  | .beforeDName =>
    match c? with
    | none => t.eofDoctype
    | some c =>
      if isWs c then t.adv
      else if c == '\x00' then { (t.err "unexpected-null-character").adv with dName := some "\uFFFD", st := .dName }
      else if c == '>' then { (t.err "missing-doctype-name").adv with dFq := true }.emitDoctype
      else { t.adv with dName := some (String.singleton (lowerAscii c)), st := .dName }
  | .dName =>
    match c? with
    | none => t.eofDoctype
    | some c =>
      if isWs c then t.adv.to .afterDName
      else if c == '>' then t.adv.emitDoctype
      else if c == '\x00' then { (t.err "unexpected-null-character").adv with dName := appendOpt t.dName '\uFFFD' }
      else { t.adv with dName := appendOpt t.dName (lowerAscii c) }
  | .afterDName =>
    match c? with
    | none => t.eofDoctype
    | some c =>
      if isWs c then t.adv
      else if c == '>' then t.adv.emitDoctype
      else if startsWithAt t.inp t.pos "public" true then { t with pos := t.pos + 6, st := .afterDPubKw }
      else if startsWithAt t.inp t.pos "system" true then { t with pos := t.pos + 6, st := .afterDSysKw }
      else { (t.err "invalid-character-sequence-after-doctype-name") with dFq := true, st := .bogusDoctype }
  | .afterDPubKw | .beforeDPub =>
    let kw := t.st == .afterDPubKw
    match c? with
    | none => t.eofDoctype
    | some c =>
      if isWs c then (if kw then t.adv.to .beforeDPub else t.adv)
      else if c == '"' || c == '\'' then
        let t := if kw then t.err "missing-whitespace-after-doctype-public-keyword" else t
        { t.adv with dPub := some "", st := if c == '"' then .dPubDq else .dPubSq }
      else if c == '>' then { (t.err "missing-doctype-public-identifier").adv with dFq := true }.emitDoctype
      else { (t.err "missing-quote-before-doctype-public-identifier") with dFq := true, st := .bogusDoctype }
  | .dPubDq | .dPubSq =>
    let q := if t.st == .dPubDq then '"' else '\''
    match c? with
    | none => t.eofDoctype
    | some c =>
      if c == q then t.adv.to .afterDPub
      else if c == '\x00' then { (t.err "unexpected-null-character").adv with dPub := appendOpt t.dPub '\uFFFD' }
      else if c == '>' then { (t.err "abrupt-doctype-public-identifier").adv with dFq := true }.emitDoctype
      else { t.adv with dPub := appendOpt t.dPub c }
  | .afterDPub | .betweenDPubSys =>
    let after := t.st == .afterDPub
    match c? with
    | none => t.eofDoctype
    | some c =>
      if isWs c then (if after then t.adv.to .betweenDPubSys else t.adv)
      else if c == '>' then t.adv.emitDoctype
      else if c == '"' || c == '\'' then
        let t := if after then t.err "missing-whitespace-between-doctype-public-and-system-identifiers" else t
        { t.adv with dSys := some "", st := if c == '"' then .dSysDq else .dSysSq }
      else { (t.err "missing-quote-before-doctype-system-identifier") with dFq := true, st := .bogusDoctype }
  | .afterDSysKw | .beforeDSys =>
    let kw := t.st == .afterDSysKw
    match c? with
    | none => t.eofDoctype
    | some c =>
      if isWs c then (if kw then t.adv.to .beforeDSys else t.adv)
      else if c == '"' || c == '\'' then
        let t := if kw then t.err "missing-whitespace-after-doctype-system-keyword" else t
        { t.adv with dSys := some "", st := if c == '"' then .dSysDq else .dSysSq }
      else if c == '>' then { (t.err "missing-doctype-system-identifier").adv with dFq := true }.emitDoctype
      else { (t.err "missing-quote-before-doctype-system-identifier") with dFq := true, st := .bogusDoctype }
  | .dSysDq | .dSysSq =>
    let q := if t.st == .dSysDq then '"' else '\''
    match c? with
    | none => t.eofDoctype
    | some c =>
      if c == q then t.adv.to .afterDSys
      else if c == '\x00' then { (t.err "unexpected-null-character").adv with dSys := appendOpt t.dSys '\uFFFD' }
      else if c == '>' then { (t.err "abrupt-doctype-system-identifier").adv with dFq := true }.emitDoctype
      else { t.adv with dSys := appendOpt t.dSys c }
  | .afterDSys =>
    match c? with
    | none => t.eofDoctype
    | some c =>
      if isWs c then t.adv
      else if c == '>' then t.adv.emitDoctype
      else (t.err "unexpected-character-after-doctype-system-identifier").to .bogusDoctype
  | .bogusDoctype =>
    match c? with
    | none => t.emitDoctype.emit .eof
    | some '>' => t.adv.emitDoctype
    | some '\x00' => (t.err "unexpected-null-character").adv
    | some _ => t.adv
  | .piOpen =>
    match c? with
    | none => (t.err "eof-in-processing-instruction").emit .eof
    | some c =>
      if isAsciiAlpha c || c == '_' then t.to .piTarget
      else { (t.err "invalid-first-character-of-processing-instruction-target") with
               st := .bogusComment, buf := "?" ++ t.tmp }
  | .piTarget =>
    match c? with
    | none => (t.err "eof-in-processing-instruction").emit .eof
    | some c =>
      if isWs c || c == '?' || c == '>' then
        if lowerStr t.tmp == "xml" || lowerStr t.tmp == "xml-stylesheet" then
          { (t.err "disallowed-processing-instruction-target") with st := .bogusComment, buf := "?" ++ t.tmp }
        else { t with st := .afterPiTarget, buf := "" }
      else if isAsciiAlnum c || c == '-' || c == '_' then { t.adv with tmp := t.tmp.push c }
      else { (t.err "invalid-processing-instruction-target") with st := .bogusComment, buf := "?" ++ t.tmp }
  | .afterPiTarget =>
    match c? with
    | some c => if isWs c then t.adv else t.to .piData
    | none => t.to .piData
  | .piData =>
    match c? with
    | none => (t.err "eof-in-processing-instruction").emit .eof
    | some '?' => t.adv.to .piQuestion
    | some '>' => { t.adv.emit (.pi t.tmp t.buf) with st := .data, buf := "" }
    | some '\x00' => { (t.err "unexpected-null-character").adv with buf := t.buf.push '\uFFFD' }
    | some c => { t.adv with buf := t.buf.push c }
  | .piQuestion =>
    match c? with
    | none => (t.err "eof-in-processing-instruction").emit .eof
    | some '>' => { t.adv.emit (.pi t.tmp t.buf) with st := .data, buf := "" }
    | some _ => { t with buf := t.buf.push '?', st := .piData }
  | .cdata =>
    if startsWithAt t.inp t.pos "]]>" false then { t with pos := t.pos + 3, st := .data }
    else match c? with
      | none => ((t.err "eof-in-cdata").emit .eof)
      | some c => t.adv.emit (.char c)

/-- Run the machine until a token is queued, and take it. -/
def Tok.pull (t : Tok) : Token × Tok :=
  go ((t.inp.size - t.pos + 2) * 16) t
where
  go : Nat → Tok → Token × Tok
    | 0, t => (.eof, t)
    | f + 1, t =>
      match t.out with
      | x :: rest => (x, { t with out := rest })
      | [] => go f t.step

end L4Factoidal.HTML
