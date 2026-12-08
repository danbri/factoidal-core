/-
L4Factoidal.HTML.FormSubmission — form submission up to navigation (HTML §4.10.21.3
"Form submission algorithm", §4.10.21.4 "Constructing the entry list", §4.10.21.5
"Selecting a form submission encoding", §4.10.21.6 "Converting an entry list to a list of
name-value pairs"), and the application/x-www-form-urlencoded serializer of the URL
Standard (§5.2) in the form's encoding.

Specifications: HTML Living Standard (whatwg/html `93967771`), URL Standard and Encoding
Standard (the commits of `WHATWG.URL.Parser` and `WHATWG.Encoding.Core`).

What is here, as values:

  * `entryList`: the entry list of a form (§4.10.21.4) over the Lean DOM arena. The values
    are the arena's: an `input`'s value is its `value` attribute, as prelude.js's `value`
    accessor keeps it; a `select`'s options and selectedness come from `DOM.FormControls`;
    a `textarea`'s value is its text.
  * `pickEncoding`: the form's encoding (§4.10.21.5): the first label of `accept-charset`
    that is an encoding, UTF-8 when it has none that is, else the document's encoding;
    then "get an output encoding".
  * `serialize`: the application/x-www-form-urlencoded serializer with an encoding: each
    name and value through "percent-encode after encoding" with the
    application/x-www-form-urlencoded percent-encode set and spaceAsPlus. A code point the
    encoding cannot encode becomes the numeric character reference `&#N;`, percent-encoded
    (`%26%23N%3B`), as the URL Standard says.
  * `plan`: the form submission algorithm's decisions: the action URL (submitter's
    `formaction`, else the form's `action`, else the document's URL), the method, the target
    name, and for GET the URL with its query replaced ("mutate action URL"), for POST the
    body of the encoding type (`entityBody`: application/x-www-form-urlencoded, text/plain
    §4.10.21.7, multipart/form-data §4.10.21.8 with a boundary that occurs in no part).
    `dialog` submits nothing here: `plan` answers `none`.
  * `decodeScriptEntries`: the entry list that the page script made (after the `formdata`
    event), with files, as node query 170 receives it.

Theorems (cheap, at the byte layer that every encoding shares): `decode_encodeBytes`
(percent-decoding a serialized component gives back exactly the encoder's bytes, so the
serialization loses nothing), `encodeBytes_no_separator` (no raw `&`, `=` or `+` is left
in a component, so splitting the query is unambiguous), `encodeBytes_ncr` (the numeric
character reference of an unencodable code point is `%26%23`, its decimal digits, `%3B`,
which is what the fast path appends), `utf8_roundTrip` (for UTF-8, decoding the
percent-decoded component gives back the string), and `parseBody_bodyChars` (the
application/x-www-form-urlencoded parser, URL §5.1, gives back every pair of a body made of
encoded names and values). `Tests` checks the fast path
(`WHATWG.URL.percentEncodeAfterEncoding`) against the spec-level composition
(`componentSpec`: html-mode encoder bytes, then `encodeByte` per byte) for every encoding
with an encoder, on encodable and unencodable inputs.

No `partial`, no `sorry`.
-/
import L4Factoidal.DOM.FormControls
import L4Factoidal.WHATWG.URL.Parser
import L4Factoidal.WHATWG.Encoding.Core
import L4Factoidal.WHATWG.Encoding.Theorems

namespace L4Factoidal.HTML.FormSubmission
open L4Factoidal.DOM L4Factoidal.DOM.Forms
open L4Factoidal.WHATWG
open L4Factoidal.WHATWG.Encoding (Encoding)

/-! ## Constructing the entry list (§4.10.21.4) -/

/-- An element with a `datalist` ancestor is barred from constraint validation and not
submitted (§4.10.21.4 step 5.1). -/
def inDatalist (d : Dom) (k : NodeId) : Bool := Id.run do
  let mut cur := (d.get k).parent
  for _ in [0:d.size + 1] do
    match cur with
    | none => return false
    | some p => if isHtml d p ["datalist"] then return true else cur := (d.get p).parent
  return false

/-- Strip and collapse ASCII whitespace (Infra), for an `option`'s text. -/
def stripCollapse (s : String) : String :=
  " ".intercalate ((s.splitToList Encoding.isAsciiWhitespace).filter (!·.isEmpty))

/-- An `option`'s value: its `value` attribute, else its text, stripped and collapsed
(§4.10.10). -/
def optionValue (d : Dom) (o : NodeId) : String :=
  match attr? d o "value" with
  | some v => v
  | none => stripCollapse ((d.textContent o).getD "")

/-- The disabledness rule shared with the DOM option collection. -/
abbrev optionDisabled := FormControls.optionDisabled

/-- The current selection of a select, shared with its script API and rendering. -/
abbrev selectedOptions := FormControls.selectedOptions

/-- The entry list of `form` (§4.10.21.4) with `submitter` (none for `form.submit()`),
and the name of the encoding for a hidden `_charset_` control. Only the controls in the
form's subtree have it as their form owner here (`DOM.Forms.formOwner`: the `form`
attribute is not read). -/
def entryList (d : Dom) (form : NodeId) (submitter : Option NodeId) (charsetName : String) :
    Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  for k in d.treeOrder form false do
    if !isHtml d k ["button", "input", "select", "textarea"] then continue
    if formOwner d k != some form then continue
    if inDatalist d k || disabledControl d k then continue
    let isInput := isHtml d k ["input"]
    let t := if isInput then inputType d k else ""
    -- buttons count only as the submitter
    let isButton := isHtml d k ["button"] || (isInput && ["submit", "image", "reset", "button"].contains t)
    if isButton && submitter != some k then continue
    if isInput && (t == "checkbox" || t == "radio") && !checkedness d k then continue
    -- an image button: its coordinate entries (0, 0: there is no pointer position here)
    if isInput && t == "image" then
      let n := (attr? d k "name").getD ""
      let pfx := if n.isEmpty then "" else n ++ "."
      out := out.push (pfx ++ "x", "0") |>.push (pfx ++ "y", "0")
      continue
    let name := (attr? d k "name").getD ""
    if name.isEmpty then continue
    if isHtml d k ["select"] then
      for o in selectedOptions d k do
        if !optionDisabled d o then out := out.push (name, optionValue d o)
    else if isInput && (t == "checkbox" || t == "radio") then
      out := out.push (name, (attr? d k "value").getD "on")
    else if isInput && t == "file" then
      out := out.push (name, "")
    else if isInput && t == "hidden" && Dom.asciiLower name == "_charset_" then
      out := out.push (name, charsetName)
    else if isHtml d k ["textarea"] then
      -- HTML §4.10.11: the element's value is its raw value (newlines normalized here; the
      -- entry list conversion gives CR LF)
      out := out.push (name, textareaApiValue d k)
    else if isInput then
      out := out.push (name, inputValue d k)
    else
      out := out.push (name, (attr? d k "value").getD "")
  return out

private def submitChoice (switched : Bool) : Dom :=
  {nodes := #[
    {type := .element, ns := some htmlNS, lname := "form", kids := #[1]},
    {type := .element, ns := some htmlNS, lname := "select", parent := some 0, kids := #[2,3,4],
      attrs := #[{lname := "name", value := "choice"}]},
    {type := .element, ns := some htmlNS, lname := "option", parent := some 1,
      attrs := #[{lname := "value", value := "original"}, {lname := "selected", value := ""}],
      checkedness := if switched then some false else none},
    {type := .element, ns := some htmlNS, lname := "option", parent := some 1,
      attrs := #[{lname := "value", value := "changed"}],
      checkedness := if switched then some true else none},
    {type := .element, ns := some htmlNS, lname := "hr", parent := some 1, kids := #[5]},
    {type := .element, ns := some htmlNS, lname := "option", parent := some 4,
      attrs := #[{lname := "value", value := "blocked"}, {lname := "selected", value := ""}]}]}

-- A blocked descendant never contributes. A programmatic selection is sent.
#guard entryList (submitChoice false) 0 none "UTF-8" == #[("choice", "original")]
#guard entryList (submitChoice true) 0 none "UTF-8" == #[("choice", "changed")]

/-- §4.10.21.6: every CR not followed by LF, and every LF not preceded by CR, becomes
CR LF. -/
def normalizeLineBreaks (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : String := ""
  for i in [0:cs.size] do
    let c := cs[i]!
    if c == '\r' then out := out.push '\r' |>.push '\n'
    else if c == '\n' then
      if i > 0 && cs[i - 1]! == '\r' then pure () else out := out.push '\r' |>.push '\n'
    else out := out.push c
  return out

/-- Converting an entry list to a list of name-value pairs (§4.10.21.6). -/
def pairs (entries : Array (String × String)) : List (String × String) :=
  entries.toList.map fun (n, v) => (normalizeLineBreaks n, normalizeLineBreaks v)

/-! ## The form's encoding (§4.10.21.5) -/

/-- Selecting a form submission encoding: the first `accept-charset` label that is an
encoding (UTF-8 when none is), else the document's encoding; then get an output encoding. -/
def pickEncoding (acceptCharset : Option String) (docEncoding : Encoding) : Encoding :=
  let enc := match acceptCharset with
    | none => docEncoding
    | some input =>
      let labels := (input.splitToList Encoding.isAsciiWhitespace).filter (!·.isEmpty)
      (labels.findSome? Encoding.getEncoding).getD .utf_8
  Encoding.getOutputEncoding enc

/-! ## The serializer (URL §5.2) in an encoding -/

/-- One name or value: percent-encode after encoding, with the
application/x-www-form-urlencoded set and spaceAsPlus. -/
def component (enc : Encoding) (s : String) : String :=
  URL.percentEncodeAfterEncoding enc (s.toList.toArray.map (·.val)) .formUrlencoded true

/-- The application/x-www-form-urlencoded serializer with `enc` (URL §5.2). -/
def serialize (enc : Encoding) (tuples : List (String × String)) : String :=
  "&".intercalate (tuples.map fun (n, v) => component enc n ++ "=" ++ component enc v)

/-! ## Entries with files, and the three encoding types (§4.10.21.4, §4.10.21.7, §4.10.21.8) -/

/-- An entry's value (§4.10.21.4): a string, or a `File` (its name, its type and its bytes). -/
inductive EntryValue where
  | str (v : String)
  | file (name type : String) (bytes : ByteArray)
  deriving Inhabited

/-- Equality of values; the bytes of two files compare as arrays. -/
def EntryValue.beq : EntryValue → EntryValue → Bool
  | .str a, .str b => a == b
  | .file n t b, .file n' t' b' => n == n' && t == t' && b.data == b'.data
  | _, _ => false

instance : BEq EntryValue := ⟨EntryValue.beq⟩

/-- An entry list: names and values, in order. -/
abbrev Entries := List (String × EntryValue)

/-- Converting an entry list to a list of name-value pairs (§4.10.21.6): a file's value is
its name; then the line breaks of names and values are normalized. -/
def toPairs (es : Entries) : List (String × String) :=
  es.map fun (n, v) => (normalizeLineBreaks n, normalizeLineBreaks (match v with | .str s => s | .file fn _ _ => fn))

/-- The bytes of `s` in `enc` (Encoding Standard "encode", mode html: an unencodable code
point becomes `&#N;`). `enc` is an output encoding (`pickEncoding` gives one); UTF-8 for an
encoding with no encoder. -/
def encodeText (enc : Encoding) (s : String) : ByteArray :=
  (Encoding.encode (s.toList.toArray.map (·.val)) (Encoding.getOutputEncoding enc)).getD s.toUTF8

/-- The text/plain encoding algorithm (§4.10.21.7): each pair as `name=value` and CR LF, the
whole encoded in the form's encoding. -/
def textPlainBody (enc : Encoding) (ps : List (String × String)) : ByteArray :=
  encodeText enc (String.join (ps.map fun (n, v) => n ++ "=" ++ v ++ "\r\n"))

/-- A field name or a filename in a `Content-Disposition` header, after encoding (§4.10.21.8):
LF becomes `%0A`, CR `%0D`, `"` `%22`. -/
def escapeHeaderBytes (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for x in b.data do
    if x == 0x0A then out := out.push 0x25 |>.push 0x30 |>.push 0x41
    else if x == 0x0D then out := out.push 0x25 |>.push 0x30 |>.push 0x44
    else if x == 0x22 then out := out.push 0x25 |>.push 0x32 |>.push 0x32
    else out := out.push x
  return out

/-- Whether `needle` occurs in `hay` (bytes). -/
def bytesContain (hay needle : ByteArray) : Bool := Id.run do
  if needle.size > hay.size then return false
  for i in [0:hay.size - needle.size + 1] do
    let mut eq := true
    for j in [0:needle.size] do
      if hay.get! (i + j) != needle.get! j then eq := false; break
    if eq then return true
  return false

/-- A file's `Content-Type` field value: its type when the type is printable ASCII with no
CR or LF (so a type cannot add a header line), else `application/octet-stream`. -/
def partType (t : String) : String :=
  if t.isEmpty || t.any (fun c => c.toNat < 0x20 || c.toNat > 0x7E) then "application/octet-stream" else t

/-- The boundary (RFC 2046 §5.1.1: it must not occur in the encapsulated parts): the first
`----FoafnautFormBoundary<k>x` that occurs in none of `pieces`. The candidates do not overlap
one another, so at most one per 26 bytes of the pieces is excluded and the loop finds one. -/
def boundaryFor (pieces : List ByteArray) : String := Id.run do
  let total := pieces.foldl (· + ·.size) 0
  for k in [0:total + 2] do
    let b := s!"----FoafnautFormBoundary{k}x"
    if pieces.all fun p => !bytesContain p b.toUTF8 then return b
  return s!"----FoafnautFormBoundary{total + 2}x"

/-- One part's encoded pieces: the escaped name, the escaped filename and type of a file, and
the value's bytes (a string value with its line breaks normalized, in `enc`; a file's bytes). -/
def partPieces (enc : Encoding) : String × EntryValue → ByteArray × Option (ByteArray × String) × ByteArray
  | (n, .str v) => (escapeHeaderBytes (encodeText enc (normalizeLineBreaks n)), none, encodeText enc (normalizeLineBreaks v))
  | (n, .file fn t bs) =>
    (escapeHeaderBytes (encodeText enc (normalizeLineBreaks n)), some (escapeHeaderBytes (encodeText enc fn), partType t), bs)

/-- The multipart/form-data encoding algorithm (§4.10.21.8, RFC 7578) with the boundary from
`boundaryFor`: the body and the boundary. -/
def multipartBody (enc : Encoding) (es : Entries) : ByteArray × String := Id.run do
  let parts := es.map (partPieces enc)
  let b := boundaryFor (parts.flatMap fun (n, f, v) => [n, v] ++ (match f with | some (fn, _) => [fn] | none => []))
  let mut out := ByteArray.empty
  for (n, f, v) in parts do
    out := out ++ s!"--{b}\r\nContent-Disposition: form-data; name=\"".toUTF8 ++ n ++ "\"".toUTF8
    match f with
    | some (fn, t) => out := out ++ "; filename=\"".toUTF8 ++ fn ++ s!"\"\r\nContent-Type: {t}".toUTF8
    | none => pure ()
    out := out ++ "\r\n\r\n".toUTF8 ++ v ++ "\r\n".toUTF8
  return (out ++ s!"--{b}--\r\n".toUTF8, b)

/-- A byte string as a string of the code points 0 to 255 (Infra "isomorphic decode"). -/
def isoDecode (b : ByteArray) : String := String.ofList (b.toList.map fun x => Char.ofNat x.toNat)

/-- The body and `Content-Type` of a POST (§4.10.21.3 "submit as entity body") for the
encoding type keyword `enctype`, in `enc`. The body is isomorphic-decoded (`isoDecode`): one
character for each byte. -/
def entityBody (enctype : String) (enc : Encoding) (es : Entries) : String × String :=
  if enctype == "multipart/form-data" then
    let (body, b) := multipartBody enc es
    (isoDecode body, s!"multipart/form-data; boundary={b}")
  else if enctype == "text/plain" then
    (isoDecode (textPlainBody enc (toPairs es)), "text/plain")
  else
    (serialize enc (toPairs es), "application/x-www-form-urlencoded")

/-- An entry list from a page script (after the `formdata` event), as the prelude sends it:
entries joined by U+0002, the fields of each joined by U+0001: "0" and the name and the
value, or "1" and the name, the filename, the type and the bytes (one character for each
byte). In each field a character U+0000 to U+0007 is U+0007 and the character 64 above it. -/
def decodeScriptEntries (s : String) : Entries :=
  if s.isEmpty then [] else
  let unesc (t : String) : String := Id.run do
    let mut out := ""
    let mut esc := false
    for c in t.toList do
      if esc then out := out.push (Char.ofNat (c.toNat - 64)); esc := false
      else if c == '\x07' then esc := true
      else out := out.push c
    return out
  (s.splitOn "\x02").filterMap fun e =>
    match (e.splitOn "\x01").map unesc with
    | ["0", n, v] => some (n, .str v)
    | ["1", n, fn, t, bs] => some (n, .file fn t (ByteArray.mk (bs.toList.toArray.map fun c => c.toNat.toUInt8)))
    | _ => none

/-! ## The submission (§4.10.21.3) -/

/-- What a GET submission does: navigate the navigable that `target` names (resolved by
the host: "" and `_self` the form's own, `_blank`, `_parent`, `_top`, or a frame name) to
`url`. -/
structure Plan where
  target : String
  url : String
  /-- `get`, or `post` with `body` (the encoded entry list, one character for each byte:
  `isoDecode`) of type `contentType` ("submit as entity body", §4.10.21.3). -/
  method : String := "get"
  body : String := ""
  contentType : String := ""
  deriving Repr, BEq, Inhabited

/-- A submit button's override of a form attribute (`formaction`, `formmethod`,
`formtarget`): only a submitter that is a submit button has them. -/
def submitterAttr (d : Dom) (submitter : Option NodeId) (name : String) : Option String :=
  match submitter with
  | some s =>
    if isHtml d s ["button"] && buttonType d s == "submit" ||
       isHtml d s ["input"] && (inputType d s == "submit" || inputType d s == "image") then attr? d s name
    else none
  | none => none

/-- The method keyword (§4.10.19.6): `get`, `post` or `dialog`; GET when missing or
invalid. -/
def method (d : Dom) (form : NodeId) (submitter : Option NodeId) : String :=
  let m := Dom.asciiLower ((submitterAttr d submitter "formmethod" <|> attr? d form "method").getD "get")
  if m == "post" || m == "dialog" then m else "get"

/-- The encoding type keyword (§4.10.19.6): the submitter's `formenctype`, else the form's
`enctype`; `application/x-www-form-urlencoded` when missing or invalid. -/
def enctype (d : Dom) (form : NodeId) (submitter : Option NodeId) : String :=
  let e := Dom.asciiLower ((submitterAttr d submitter "formenctype" <|> attr? d form "enctype").getD "")
  if e == "multipart/form-data" || e == "text/plain" then e else "application/x-www-form-urlencoded"

/-- The schemes a form may post to: a POST goes to a server, never to a `file:`, `data:`,
`javascript:` or `mailto:` URL. -/
def postScheme (scheme : String) : Bool := scheme == "http" || scheme == "https"

/-- The target of the submission (§4.10.21.3 step 18, "get an element's target"): the
submitter's `formtarget`, else the form's `target`, else `baseTarget` (the first `base`
element's `target` in the document). -/
def target (d : Dom) (form : NodeId) (submitter : Option NodeId) (baseTarget : String) : String :=
  (submitterAttr d submitter "formtarget" <|> attr? d form "target").getD baseTarget

/-- The form submission algorithm for `form` with `submitter`, in a document with URL
`docURL` (its base URL) and encoding `docEncoding`. The entry list is `scriptEntries` when the
page's script made it (the `formdata` event ran, so a listener's entries are in it), else the
form's own (`entryList`). GET, when the action is an http(s), `data:` or `file:` URL: the
navigation it makes ("mutate action URL": the query becomes the urlencoded entry list in the
form's encoding, whatever the encoding type). POST, when the action is http(s) (`postScheme`):
the action URL and the body of the encoding type (`entityBody`: urlencoded, `text/plain` or
`multipart/form-data`; "submit as entity body"). `none` when it navigates nowhere here: the
action does not parse, `dialog`, `javascript:` and `mailto:` URLs.
`getSchemes`: schemes of the user agent's own pages that a GET submits to as to http ("mutate
action URL"). §4.10.21.3 leaves a scheme not in its table to the user agent, which should act
as for a similar scheme; none by default. A POST never goes to one (`plan_post_http`). -/
def plan (d : Dom) (form : NodeId) (submitter : Option NodeId) (docURL : String) (docEncoding : Encoding)
    (baseTarget : String := "") (getSchemes : List String := []) (scriptEntries : Option Entries := none) : Option Plan :=
  let action := (submitterAttr d submitter "formaction" <|> attr? d form "action").getD ""
  let action := if action.isEmpty then docURL else action
  match URL.parseUrl action (if docURL.isEmpty then none else some docURL) with
  | none => none
  | some parsed =>
    let enc := pickEncoding (attr? d form "accept-charset") docEncoding
    let es : Entries := scriptEntries.getD ((entryList d form submitter enc.name).toList.map fun (n, v) => (n, .str v))
    if method d form submitter == "get" then
      if ["http", "https", "data", "file"].contains parsed.scheme || getSchemes.contains parsed.scheme then
        some { target := target d form submitter baseTarget, url := { parsed with query := some (serialize enc (toPairs es)) }.href }
      else none
    else if method d form submitter == "post" && postScheme parsed.scheme then
      let (body, ct) := entityBody (enctype d form submitter) enc es
      some { target := target d form submitter baseTarget, url := parsed.href, method := "post", body := body,
             contentType := ct }
    else none

/-- Kind: property of `plan`. Says: a submission Lean plans is a GET or a POST, nothing else.
Does not say: that the host makes the request, or anything of its URL. -/
theorem plan_method {d : Dom} {form : NodeId} {submitter : Option NodeId} {docURL : String}
    {docEncoding : Encoding} {baseTarget : String} {getSchemes : List String} {p : Plan}
    (h : plan d form submitter docURL docEncoding baseTarget getSchemes = some p) : p.method = "get" ∨ p.method = "post" := by
  simp only [plan] at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; exact Or.inl rfl
      · cases h
    · split at h
      · cases h; exact Or.inr rfl
      · cases h

/-- Kind: security property of `plan`. Says: a POST goes only to an http or https URL that the
action parsed to (`postScheme`), so a form never sends its fields in a body to a `file:`,
`data:`, `javascript:` or `mailto:` URL; and a GET has no body. Does not say: which origin the
URL has (a form may post to another site, as on the web), or that the URL is reachable. -/
theorem plan_post_http {d : Dom} {form : NodeId} {submitter : Option NodeId} {docURL : String}
    {docEncoding : Encoding} {baseTarget : String} {getSchemes : List String} {p : Plan}
    (h : plan d form submitter docURL docEncoding baseTarget getSchemes = some p) :
    (p.method = "post" → ∃ u : URL.Url, postScheme u.scheme = true ∧ p.url = u.href) ∧ (p.method = "get" → p.body = "") := by
  simp only [plan] at h
  split at h
  · cases h
  · rename_i parsed _
    split at h
    · split at h
      · cases h; exact ⟨fun hm => by simp at hm, fun _ => rfl⟩
      · cases h
    · split at h
      · rename_i hc
        cases h
        refine ⟨fun _ => ⟨parsed, ?_, rfl⟩, fun hm => by simp at hm⟩
        simp only [Bool.and_eq_true] at hc
        exact hc.2
      · cases h

/-! ## The byte layer, at the level of the specification

`encodeByte` is URL §1.3 "percent-encode after encoding" step 5.3 for one byte with the
application/x-www-form-urlencoded set and spaceAsPlus; `decodeChars` is "percent-decode"
after the application/x-www-form-urlencoded parser's `+` to space. -/

def hexDigit (n : Nat) : Char := URL.hexUpper n

/-- The value of an upper- or lower-case hex digit. -/
def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def encodeByte (b : UInt8) : List Char :=
  if b == 0x20 then ['+']
  else if URL.inFormUrlencoded b.toNat then ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]
  else [Char.ofNat b.toNat]

def encodeBytes (bs : List UInt8) : List Char := bs.flatMap encodeByte

/-- `+` is a space, `%` and two hex digits the byte they name, any other ASCII character
its byte. Specification only (the theorems below): not compiled. -/
noncomputable def decodeChars : List Char → List UInt8
  | [] => []
  | '+' :: r => 0x20 :: decodeChars r
  | '%' :: h :: l :: r =>
    match hexVal? h, hexVal? l with
    | some x, some y => (x * 16 + y).toUInt8 :: decodeChars r
    | _, _ => 0x25 :: decodeChars (h :: l :: r)
  | c :: r => c.toNat.toUInt8 :: decodeChars r

/-- A component at the level of the specification: the encoder's bytes in mode html (an
unencodable code point becomes `&#N;`), then `encodeByte` per byte. -/
def componentSpec (enc : Encoding) (s : String) : String :=
  match Encoding.encode (s.toList.toArray.map (·.val)) (Encoding.getOutputEncoding enc) with
  | some bs => String.ofList (encodeBytes bs.toList)
  | none => String.ofList (encodeBytes (String.toUTF8 s).toList)

private theorem hexVal_hexDigit : ∀ x : Fin 16, hexVal? (hexDigit x.val) = some x.val := by decide

/-- What `encodeByte` makes of a byte it does not percent-encode. -/
private theorem plain_bytes : ∀ n : Fin 256, (UInt8.ofNat n.val) ≠ 0x20 → URL.inFormUrlencoded (UInt8.ofNat n.val).toNat = false →
    (Char.ofNat (UInt8.ofNat n.val).toNat).toNat.toUInt8 = UInt8.ofNat n.val ∧
      Char.ofNat (UInt8.ofNat n.val).toNat ≠ '%' ∧ Char.ofNat (UInt8.ofNat n.val).toNat ≠ '+' := by
  decide +kernel

private theorem plain_byte (b : UInt8) (h1 : b ≠ 0x20) (h2 : URL.inFormUrlencoded b.toNat = false) :
    (Char.ofNat b.toNat).toNat.toUInt8 = b ∧ Char.ofNat b.toNat ≠ '%' ∧ Char.ofNat b.toNat ≠ '+' := by
  have := plain_bytes ⟨b.toNat, b.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at this
  exact this h1 h2

theorem decodeChars_other (c : Char) (r : List Char) (h1 : c ≠ '+') (h2 : c ≠ '%') :
    decodeChars (c :: r) = c.toNat.toUInt8 :: decodeChars r := by
  rcases r with _ | ⟨h, _ | ⟨l, r⟩⟩ <;> simp [decodeChars, h2] <;> simp [decodeChars, h1, h2]

theorem decode_encodeByte (b : UInt8) (r : List Char) :
    decodeChars (encodeByte b ++ r) = b :: decodeChars r := by
  unfold encodeByte
  by_cases h1 : b = 0x20
  · subst h1; simp [decodeChars]
  · by_cases h2 : URL.inFormUrlencoded b.toNat = true
    · have hb : b.toNat < 256 := b.toNat_lt
      have hx := hexVal_hexDigit ⟨b.toNat / 16, by omega⟩
      have hy := hexVal_hexDigit ⟨b.toNat % 16, by omega⟩
      simp only [h1, h2, if_false, if_true, beq_iff_eq, List.cons_append, List.nil_append]
      simp only [decodeChars, hx, hy]
      congr 1
      apply UInt8.toNat.inj
      simp [UInt8.toNat_ofNat]
      omega
    · have h2' : URL.inFormUrlencoded b.toNat = false := by simpa using h2
      obtain ⟨hv, hp, hplus⟩ := plain_byte b h1 h2'
      simp only [h1, h2', beq_iff_eq, if_false, Bool.false_eq_true, List.cons_append, List.nil_append]
      rw [decodeChars_other _ _ hplus hp, hv]

/-- Percent-decoding a serialized component gives back exactly the bytes: the
serialization loses nothing, in every encoding. -/
theorem decode_encodeBytes (bs : List UInt8) : decodeChars (encodeBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b r ih => simp only [encodeBytes, List.flatMap_cons] at *; rw [decode_encodeByte, ih]

private theorem no_sep_bytes : ∀ n : Fin 256, '&' ∉ encodeByte (UInt8.ofNat n.val) ∧ '=' ∉ encodeByte (UInt8.ofNat n.val) := by
  decide +kernel

private theorem no_sep_byte (b : UInt8) : '&' ∉ encodeByte b ∧ '=' ∉ encodeByte b := by
  have := no_sep_bytes ⟨b.toNat, b.toNat_lt⟩
  simpa only [UInt8.ofNat_toNat] using this

/-- No raw `&` or `=` is left in a component, and a `+` only stands for a space: splitting
the query at `&` and `=` finds the names and values again. -/
theorem encodeBytes_no_separator (bs : List UInt8) :
    '&' ∉ encodeBytes bs ∧ '=' ∉ encodeBytes bs := by
  simp only [encodeBytes, List.mem_flatMap, not_exists, not_and]
  exact ⟨fun b _ => (no_sep_byte b).1, fun b _ => (no_sep_byte b).2⟩

private theorem digit_bytes : ∀ k : Fin 10, encodeByte (48 + k.val).toUInt8 = [Char.ofNat (48 + k.val)] := by
  decide

private theorem encodeByte_digit (c : Char) (h : c.isDigit = true) : encodeByte c.toNat.toUInt8 = [c] := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : 48 ≤ c.toNat := h1
  have h2' : c.toNat ≤ 57 := h2
  have := digit_bytes ⟨c.toNat - 48, by omega⟩
  simp only [show 48 + (c.toNat - 48) = c.toNat by omega, Char.ofNat_toNat] at this
  exact this

private theorem encodeBytes_digits (cs : List Char) (h : ∀ c ∈ cs, c.isDigit = true) :
    encodeBytes (cs.map (·.toNat.toUInt8)) = cs := by
  induction cs with
  | nil => rfl
  | cons c r ih =>
    simp only [encodeBytes, List.map_cons, List.flatMap_cons] at *
    rw [encodeByte_digit c (h c (by simp)), ih (fun x hx => h x (by simp [hx]))]
    rfl

/-- The numeric character reference of an unencodable code point (`&#N;`, Encoding
Standard "encode" in mode html) serializes as `%26%23`, the decimal digits of `N`, `%3B`:
the text the fast path (`WHATWG.URL.percentEncodeAfterEncoding`) appends for an error. -/
theorem encodeBytes_ncr (n : Nat) :
    encodeBytes ([0x26, 0x23] ++ Encoding.decimalBytes n ++ [0x3B]) =
      "%26%23".toList ++ (toString n).toList ++ "%3B".toList := by
  have hd : ∀ c ∈ (toString n).toList, c.isDigit = true := by
    intro c hc
    have : (toString n).toList = Nat.toDigits 10 n := by
      show (Nat.repr n).toList = _
      simp [Nat.repr, String.toList_ofList]
    rw [this] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [encodeBytes, List.flatMap_append] at *
  rw [show (Encoding.decimalBytes n).flatMap encodeByte = encodeBytes ((toString n).toList.map (·.toNat.toUInt8)) from rfl,
    encodeBytes_digits _ hd]
  rfl

/-- For UTF-8, the percent-decoded component is the string's UTF-8 bytes, which decode
to the string. -/
theorem utf8_roundTrip (s : String) :
    ∃ bs : ByteArray, bs.toList = decodeChars (encodeBytes s.toUTF8.toList) ∧
      Encoding.utf8DecodeWithoutBOMOrFail bs = some s :=
  ⟨s.toUTF8, (decode_encodeBytes _).symm, Encoding.utf8DecodeWithoutBOMOrFail_toUTF8 s⟩

/-! ## The urlencoded body parses back to its pairs -/

/-- Split at every `c` (specification only: not compiled). -/
noncomputable def splitBy (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: r => if x = c then [] :: splitBy c r else
      match splitBy c r with
      | [] => [[x]]
      | a :: rest => (x :: a) :: rest

theorem splitBy_noSep (c : Char) (a : List Char) (h : c ∉ a) : splitBy c a = [a] := by
  induction a with
  | nil => rfl
  | cons x r ih =>
    have hx : x ≠ c := fun e => h (e ▸ List.mem_cons_self ..)
    have hr : c ∉ r := fun m => h (List.mem_cons_of_mem _ m)
    simp [splitBy, hx, ih hr]

theorem splitBy_append (c : Char) (a b : List Char) (h : c ∉ a) :
    splitBy c (a ++ c :: b) = a :: splitBy c b := by
  induction a with
  | nil => simp [splitBy]
  | cons x r ih =>
    have hx : x ≠ c := fun e => h (e ▸ List.mem_cons_self ..)
    have hr : c ∉ r := fun m => h (List.mem_cons_of_mem _ m)
    simp [splitBy, hx, ih hr]

theorem splitBy_intercalate (c : Char) (xs : List (List Char)) (hne : xs ≠ []) (h : ∀ x ∈ xs, c ∉ x) :
    splitBy c ([c].intercalate xs) = xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x r ih =>
    cases r with
    | nil => simpa using splitBy_noSep c x (h x (by simp))
    | cons y r' =>
      rw [List.intercalate_cons_cons]
      simp only [List.append_assoc, List.singleton_append]
      rw [splitBy_append c x _ (h x (by simp)), ih (by simp) (fun z hz => h z (by simp [hz]))]

/-- One pair of the urlencoded body: name, `=`, value (components of bytes). -/
def pairChars (p : List UInt8 × List UInt8) : List Char := encodeBytes p.1 ++ '=' :: encodeBytes p.2

/-- The urlencoded body over the encoders' bytes of each name and value (URL §5.2). -/
def bodyChars (ps : List (List UInt8 × List UInt8)) : List Char := ['&'].intercalate (ps.map pairChars)

/-- The application/x-www-form-urlencoded parser (URL §5.1) on a body with no empty sequence:
split at `&`, then at `=`, then percent-decode (specification only). -/
noncomputable def parseBody (s : List Char) : List (List UInt8 × List UInt8) :=
  if s = [] then [] else (splitBy '&' s).map fun seg =>
    match splitBy '=' seg with
    | [n, v] => (decodeChars n, decodeChars v)
    | _ => ([], [])

theorem parse_pair (p : List UInt8 × List UInt8) :
    (match splitBy '=' (pairChars p) with
     | [n, v] => (decodeChars n, decodeChars v)
     | _ => ([], [])) = p := by
  obtain ⟨n, v⟩ := p
  have hn := (encodeBytes_no_separator n).2
  have hv := (encodeBytes_no_separator v).2
  simp only [pairChars]
  rw [splitBy_append _ _ _ hn, splitBy_noSep _ _ hv]
  simp [decode_encodeBytes]

theorem pairChars_noAmp (p : List UInt8 × List UInt8) : '&' ∉ pairChars p := by
  simp only [pairChars, List.mem_append, List.mem_cons, not_or]
  exact ⟨(encodeBytes_no_separator _).1, by decide, (encodeBytes_no_separator _).1⟩

/-- Kind: round trip. Says: parsing the urlencoded body of any list of encoded pairs gives the
pairs back, names and values, in order; with `decode_encodeBytes`, the body loses nothing of
the encoder's bytes. Does not say: that `serialize` (the fast path) is `bodyChars` (`#guard`s
in `FormSubmissionTests` compare them), or that the encoder's bytes decode to the original
string in a legacy encoding (an unencodable code point is sent as `&#N;`). -/
theorem parseBody_bodyChars (ps : List (List UInt8 × List UInt8)) : parseBody (bodyChars ps) = ps := by
  cases ps with
  | nil => simp [parseBody, bodyChars]
  | cons p r =>
    have hne : (p :: r).map pairChars ≠ [] := by simp
    have hbody : bodyChars (p :: r) ≠ [] := by
      intro e
      have : pairChars p = [] := by
        cases r with
        | nil => simpa [bodyChars] using e
        | cons q r' => simp [bodyChars, List.intercalate_cons_cons] at e
      simp [pairChars] at this
    unfold parseBody
    rw [if_neg hbody, bodyChars, splitBy_intercalate _ _ hne (fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      exact pairChars_noAmp q)]
    simp only [List.map_map]
    conv => rhs; rw [← List.map_id (p :: r)]
    apply List.map_congr_left
    intro q _
    exact parse_pair q


end L4Factoidal.HTML.FormSubmission
