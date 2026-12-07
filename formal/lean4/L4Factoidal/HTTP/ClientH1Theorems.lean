import L4Factoidal.HTTP.ClientH1Wire

/-!
# Theorems of the HTTP/1.1 client exchange: field syntax and message body length

Issue: https://github.com/danbri/factoidal-core/issues/1480 (theorems for the HTTP/1.1 and
HTTP/2 code of the native browser). The request bytes and the response framing of
`L4Factoidal.HTTP.ClientH1` come from the toolchain's `Std.Http.Protocol.H1`. These theorems
are about that code, read-only, as `ClientH1` uses it.

* Header injection (RFC 9110 §5.1, §5.5; RFC 9112 §5): the request head is encoded as the
  request line, then one `fieldLine` for each field, then CR LF (`encode_request_head`). In each
  field line the name is a token (`fieldName_token`) and the value has no CR, LF or NUL
  (`fieldLine_safe`). The types `Header.Name` and `Header.Value` carry these facts, so every
  request head that reaches the codec has them; no check at run time is needed.
* Message body length and smuggling (RFC 9112 §6.1, §6.3): the codec's framing function
  `Message.Head.getSize` gives no length for a message with both Transfer-Encoding and
  Content-Length (`getSize_te_cl`), or with a Content-Length field count other than one
  (`getSize_cl_count`), and gives "chunked" only for one Transfer-Encoding field whose last
  coding is chunked, with no Content-Length, not in HTTP/1.0 (`getSize_chunked`).

* The adapter's own framing decision (RFC 9112 §6.3): `ClientH1` reads each response head
  and decides the framing with `ClientH1.framing` before the codec sees the bytes. A response
  whose last transfer coding is not chunked, or that has no framing field, is read until the
  server closes the connection (`framing_te_not_chunked_untilClose`,
  `framing_no_fields_untilClose`, `framing_untilClose_cases`); a response with both
  Transfer-Encoding and Content-Length is refused (`framing_te_cl_invalid`,
  `framing_te_cl_noLength`). `ClientH1.receive_untilClose_incomplete` and
  `ClientH1.receiveStream_untilClose_incomplete` say that such a body is complete only at EOF.

The step function of the codec (`Machine.step`) is a `partial def`, so no theorem reaches
from `getSize` to the bytes that `ClientH1.receive` gives. The `#guard`s at the end run the
exchange on each rule of RFC 9112 §6.3 instead.
-/

namespace L4Factoidal.HTTP.ClientH1Theorems

open Std.Http Std.Http.Internal Std.Http.Protocol.H1

/-! ## Field names and values -/

private theorem mem_intercalate' {α} (P : α → Prop) (sep : List α) (ls : List (List α))
    (hs : ∀ y ∈ sep, P y) (hl : ∀ l ∈ ls, ∀ y ∈ l, P y) : ∀ y ∈ sep.intercalate ls, P y := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    cases ls with
    | nil => simpa using hl l (by simp)
    | cons l' ls' =>
      intro y hy
      rw [List.intercalate_cons_cons] at hy
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact hl l (by simp) y hy
      · exact hs y hy
      · exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) y hy

private theorem length_intercalate_map {α} (f : List α → List α) (hf : ∀ l, (f l).length = l.length)
    (sep : List α) (ls : List (List α)) :
    (sep.intercalate (ls.map f)).length = (sep.intercalate ls).length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    cases ls with
    | nil => simp [hf]
    | cons l' ls' =>
      rw [List.map_cons, List.map_cons, List.intercalate_cons_cons, List.intercalate_cons_cons]
      simp only [List.length_append, hf]
      rw [← List.map_cons, ih]

private theorem splitOnP_mem {α} (p : α → Bool) (P : α → Prop) :
    ∀ (as : List α), (∀ y ∈ as, P y) → ∀ l ∈ as.splitOnP p, ∀ y ∈ l, P y := by
  intro as
  induction as with
  | nil => simp
  | cons x xs ih =>
    intro hall l hl y hy
    rw [List.splitOnP_cons_eq_if_modifyHead] at hl
    have hxs : ∀ y ∈ xs, P y := fun y h => hall y (List.mem_cons_of_mem _ h)
    split at hl
    · simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp at hy
      · exact ih hxs l hl y hy
    · cases hR : xs.splitOnP p with
      | nil => exact absurd hR (List.splitOnP_ne_nil _ _)
      | cons r rs =>
        rw [hR] at hl
        simp only [List.modifyHead_cons, List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hall _ List.mem_cons_self
          · exact ih hxs r (by rw [hR]; exact List.mem_cons_self) y hy
        · exact ih hxs l (by rw [hR]; exact List.mem_cons_of_mem _ hl) y hy

/-- The characters of `capitalize`: the first one through `toUpper`, the rest unchanged. -/
private theorem capitalize_toList (s : String) :
    s.capitalize.toList = match s.toList with
      | [] => []
      | c :: cs => c.toUpper :: cs := by
  show (String.ofList (String.Pos.Raw.utf8SetAux _ s.toList 0 0)).toList = _
  rw [String.toList_ofList]
  show String.Pos.Raw.utf8SetAux (String.Pos.Raw.utf8GetAux s.toList 0 0).toUpper s.toList 0 0 = _
  cases s.toList with
  | nil => rfl
  | cons c cs => simp [String.Pos.Raw.utf8SetAux, String.Pos.Raw.utf8GetAux]

private theorem tchar_upper (x : Char) (h1 : 'A'.val ≤ x.val) (h2 : x.val ≤ 'Z'.val) : Char.tchar x = true := by
  have : Char.isUpper x = true := by
    simp only [Char.isUpper, decide_eq_true_eq]; exact ⟨h1, h2⟩
  simp [Char.tchar, Char.isAlpha, this]

private theorem tchar_toUpper (c : Char) (h : Char.tchar c = true) : Char.tchar c.toUpper = true := by
  unfold Char.toUpper
  split
  · rename_i hl
    obtain ⟨h1, h2⟩ := hl
    have hk : ('A'.val - 'a'.val).toNat = 4294967264 := by decide
    have ha : ('A'.val).toNat = 65 := by decide
    have hz : ('Z'.val).toNat = 90 := by decide
    have hla : ('a'.val).toNat = 97 := by decide
    have hlz : ('z'.val).toNat = 122 := by decide
    rw [UInt32.le_iff_toNat_le] at h1 h2
    apply tchar_upper
    · show 'A'.val ≤ c.val + ('A'.val - 'a'.val)
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, hk, ha]; omega
    · show c.val + ('A'.val - 'a'.val) ≤ 'Z'.val
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, hk, hz]; omega
  · exact h

private theorem name_chars (n : Header.Name) : n.value.toList ≠ [] ∧ ∀ c ∈ n.value.toList, Char.tchar c = true := by
  have h := n.isValidHeaderValue
  simp only [Header.IsValidHeaderName, isToken] at h
  simpa [List.all_eq_true] using h

private def capList (l : List Char) : List Char := (String.ofList l).capitalize.toList

private theorem canonical_toList (n : Header.Name) :
    (toString n).toList = ['-'].intercalate ((n.value.toList.splitOn '-').map capList) := by
  show (((n.value.split '-').map (·.copy.capitalize)).intercalateString "-").toList = _
  rw [Std.Iter.intercalateString_eq, Std.Iter.toList_map]
  simp only [String.toList_intercalate, List.map_map]
  have hs : "-".toSlice.copy.toList = ['-'] := by decide
  rw [hs]
  congr 1
  have := String.toList_split_char (s := n.value) (c := '-')
  have e : (List.map (String.toList ∘ toString ∘ fun x : String.Slice => x.copy.capitalize) (n.value.split '-').toList)
      = List.map (fun s : String => s.capitalize.toList) (List.map String.Slice.copy (n.value.split '-').toList) := by
    rw [List.map_map]; rfl
  rw [e, this, List.map_map]; rfl

/-- Kind: security theorem (header injection; RFC 9110 §5.1 field names). Says: the text that
the toolchain codec writes for a field name (`toString`, the canonical capitalisation of the
stored lower-case name) is a nonempty string of `tchar` characters, that is, an RFC 9110 token.
Does not say: that the name is the one the page or the host asked for (see `fieldLine_safe` for
the value), nor anything of HTTP/2, where names are lower case. -/
theorem fieldName_token (n : Header.Name) :
    (toString n).toList ≠ [] ∧ ∀ c ∈ (toString n).toList, Char.tchar c = true := by
  obtain ⟨hne, hall⟩ := name_chars n
  rw [canonical_toList]
  constructor
  · intro h
    have hl := congrArg List.length h
    rw [length_intercalate_map capList (fun l => by
      unfold capList; rw [capitalize_toList, String.toList_ofList]; cases l <;> rfl),
      List.intercalate_splitOn] at hl
    exact hne (List.eq_nil_of_length_eq_zero hl)
  · apply mem_intercalate' (fun c => Char.tchar c = true) ['-'] _ (by decide)
    intro l hl y hy
    simp only [List.mem_map] at hl
    obtain ⟨piece, hp, rfl⟩ := hl
    have hpiece := splitOnP_mem (· == '-') (fun c => Char.tchar c = true) _ hall piece
      (by rw [← List.splitOn_eq_splitOnP]; exact hp)
    unfold capList at hy
    rw [capitalize_toList, String.toList_ofList] at hy
    cases piece with
    | nil => simp at hy
    | cons c cs =>
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact tchar_toUpper c (hpiece c List.mem_cons_self)
      · exact hpiece y (List.mem_cons_of_mem _ hy)

private theorem fieldContent_safe (c : Char) (h : Char.fieldContent c = true) :
    c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\x00' := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

private theorem value_chars (v : Header.Value) : ∀ c ∈ v.value.toList, Char.fieldContent c = true := by
  have h := v.isValidHeaderValue
  simp only [Header.IsValidHeaderValue] at h
  have := h.1
  simpa [List.all_eq_true] using this

/-- Kind: lemma. Says: a token character is not CR, LF, NUL, colon, space or tab, so a field
name cannot end its line or its name early. -/
theorem tchar_safe (c : Char) (h : Char.tchar c = true) :
    c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\x00' ∧ c ≠ ':' ∧ c ≠ ' ' ∧ c ≠ '\t' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

/-- The text that the toolchain codec writes for one field: the same interpolation as the
`Encode .v11 Headers` instance (`encode_request_head` holds by `rfl`). -/
def fieldLine (name : Header.Name) (value : Header.Value) : String := s!"{name}: {value}\r\n"

/-- The request line that the codec writes before the fields. -/
def requestLine (buffer : ChunkedBuffer) (req : Request.Head) : ChunkedBuffer :=
  let buffer := Encode.encode (v := .v11) buffer req.method
  let buffer := buffer.writeChar ' '
  let buffer := Encode.encode (v := .v11) buffer req.uri
  let buffer := buffer.writeChar ' '
  let buffer := Encode.encode (v := .v11) buffer req.version
  buffer.writeString "\r\n"

/-- Kind: boundary theorem (definitional). Says: the codec encodes a request head as the
request line, then `fieldLine` of each field in the order of `headers.toArray`, then CR LF. So
the field lines of a serialised request are exactly the `fieldLine`s of its fields.
Does not say: which fields the codec's machine adds before it encodes (Content-Length and
Connection, `ClientH1.start`), nor anything of the body bytes. -/
theorem encode_request_head (buffer : ChunkedBuffer) (req : Request.Head) :
    Encode.encode (v := .v11) buffer req =
      (req.headers.toArray.foldl (fun b (n, v) => b.writeString (fieldLine n v))
        (requestLine buffer req)).writeString "\r\n" := rfl

/-- Kind: security theorem (header injection; RFC 9110 §5.1 and §5.5, RFC 9112 §5). Says: the
line that the codec writes for any field is `name ++ ": " ++ value ++ CR LF`, where the name is a
nonempty token (so it has no CR, LF, NUL, colon or white space) and the value has no CR, LF or
NUL. So no field name or value of a request can end its line, add a field or start a body.
Does not say: that the value is what the page asked for (`Header.Value.ofString?` trims white
space and refuses a value with a control character), nor anything of the request target. -/
theorem fieldLine_safe (n : Header.Name) (v : Header.Value) :
    fieldLine n v = toString n ++ ": " ++ v.value ++ "\r\n" ∧
      (toString n).toList ≠ [] ∧ (∀ c ∈ (toString n).toList, Char.tchar c = true) ∧
      (∀ c ∈ v.value.toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\x00') := by
  refine ⟨?_, (fieldName_token n).1, (fieldName_token n).2, ?_⟩
  · simp [fieldLine]; rfl
  · intro c hc
    exact fieldContent_safe c (value_chars v c hc)

/-- Kind: security theorem (header injection, every field of a request). Says: every field of
a request head is written by a line that `fieldLine_safe` describes.
Does not say: anything of fields that are not in `req.headers`. -/
theorem request_fields_safe (req : Request.Head) :
    ∀ f ∈ req.headers.toArray.toList,
      (toString f.1).toList ≠ [] ∧ (∀ c ∈ (toString f.1).toList, Char.tchar c = true) ∧
        (∀ c ∈ f.2.value.toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\x00') :=
  fun f _ => (fieldLine_safe f.1 f.2).2

/-! ## Message body length (RFC 9112 §6.1, §6.3) -/

/-- Kind: security theorem (request smuggling, RFC 9112 §6.1 and §6.3 rule 3). Says: a message
with both a Transfer-Encoding field and a Content-Length field gets no length from the codec's
framing function, so it is refused, whatever the values.
Does not say: that the codec's step function calls this function on every response (it is a
`partial def`; the `#guard`s below run it). -/
theorem getSize_te_cl {dir} (m : Message.Head dir) (b : Bool) (te cl : Array Header.Value)
    (hte : m.headers.getAll? .transferEncoding = some te)
    (hcl : m.headers.getAll? .contentLength = some cl) : m.getSize b = none := by
  unfold Message.Head.getSize
  rw [hte, hcl]
  rcases te with ⟨_ | ⟨t, _ | ⟨t2, rest⟩⟩⟩
  · rfl
  · show (match Header.TransferEncoding.isChunked <$> Header.TransferEncoding.parse t, some cl with
      | some true, none => _ | _, _ => none) = none
    rcases (Header.TransferEncoding.isChunked <$> Header.TransferEncoding.parse t) with _ | _ | _ <;> rfl
  · rfl


/-- Kind: security theorem (request smuggling, RFC 9112 §6.3 rule 5). Says: a message with no
Transfer-Encoding and a Content-Length field count other than one (two equal values included)
gets no length: differing Content-Length values are refused. Refusing two equal values is
stricter than RFC 9110 §8.6 requires.
Does not say: what one Content-Length field with a list (`4, 5`) gives; the `#guard`s show it
is refused. -/
theorem getSize_cl_count {dir} (m : Message.Head dir) (b : Bool) (arr : Array Header.Value)
    (hte : m.headers.getAll? .transferEncoding = none)
    (hcl : m.headers.getAll? .contentLength = some arr) (hn : arr.size ≠ 1) : m.getSize b = none := by
  unfold Message.Head.getSize
  rw [hte, hcl]
  rcases arr with ⟨_ | ⟨a, _ | ⟨a2, rest⟩⟩⟩
  · rfl
  · simp at hn
  · rfl


/-- Kind: correctness theorem (RFC 9112 §6.3 rule 4, §6.1). Says: the codec reads a chunked
body only when there is exactly one Transfer-Encoding field, its codings end in chunked
(`isChunked`), there is no Content-Length field, and the message is not HTTP/1.0.
Does not say: that `TransferEncoding.parse` reads RFC 9112 §6.1 syntax exactly. -/
theorem getSize_chunked {dir} (m : Message.Head dir) (b : Bool) (h : m.getSize b = some .chunked) :
    ∃ v, m.headers.getAll? .transferEncoding = some #[v] ∧
      (Header.TransferEncoding.isChunked <$> Header.TransferEncoding.parse v) = some true ∧
      m.headers.getAll? .contentLength = none ∧ m.version ≠ .v10 := by
  unfold Message.Head.getSize at h
  cases hte : m.headers.getAll? .transferEncoding with
  | none =>
    rw [hte] at h
    cases hcl : m.headers.getAll? .contentLength with
    | none => rw [hcl] at h; cases b <;> cases h
    | some arr =>
      rw [hcl] at h
      rcases arr with ⟨_ | ⟨a, _ | ⟨a2, rest⟩⟩⟩
      · cases h
      · change (Body.Length.fixed <$> (Header.ContentLength.parse a |>.map (·.length))) = _ at h
        cases hp : Header.ContentLength.parse a <;> rw [hp] at h <;> cases h
      · cases h
  | some arr =>
    rw [hte] at h
    rcases arr with ⟨_ | ⟨t, _ | ⟨t2, rest⟩⟩⟩
    · cases h
    · refine ⟨t, rfl, ?_⟩
      change (match Header.TransferEncoding.isChunked <$> Header.TransferEncoding.parse t,
          m.headers.getAll? .contentLength with
        | some true, none => if m.version == .v10 then none else some .chunked
        | _, _ => none) = some Body.Length.chunked at h
      revert h
      generalize hc : (Header.TransferEncoding.isChunked <$> Header.TransferEncoding.parse t) = c
      cases hcl : m.headers.getAll? .contentLength with
      | none =>
        rcases c with _ | _ | _
        · intro h; cases h
        · intro h; cases h
        · intro h
          refine ⟨rfl, rfl, ?_⟩
          intro hv
          rw [hv] at h; cases h
      | some cl =>
        rcases c with _ | _ | _ <;> intro h <;> cases h
    · cases h

#print axioms fieldName_token
#print axioms fieldLine_safe
#print axioms request_fields_safe
#print axioms encode_request_head
#print axioms getSize_te_cl
#print axioms getSize_cl_count
#print axioms getSize_chunked

/-! ## The adapter's framing decision (RFC 9112 §6.3)

`ClientH1.framing` decides how the body of a response ends, before the codec sees the bytes. -/

open ClientH1 (Framing framing framingFields bodyForbidden transferCodings transferFraming
  contentLengthFraming)

private theorem contentLengthFraming_cases (values : Array Header.Value) :
    contentLengthFraming values = .invalid ∨ ∃ n, contentLengthFraming values = .fixed n := by
  unfold contentLengthFraming
  split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

private theorem framing_fields (method : Method) (head : Response.Head)
    (hb : bodyForbidden method head.status.toCode = false) (hc : (method == .connect) = false) :
    framing method head = framingFields head := by
  simp [framing, hb, hc]

/-- Kind: protocol theorem (RFC 9112 §6.3 rule 4; issue 1480). Says: a response that can have a
body, with Transfer-Encoding fields whose last coding is not chunked and no Content-Length, in
HTTP/1.1, has a body that ends when the server closes the connection.
Does not say: that the codings are known to the client (it does not decode them). -/
theorem framing_te_not_chunked_untilClose (method : Method) (head : Response.Head)
    (te : Array Header.Value) (codings : List String)
    (hb : bodyForbidden method head.status.toCode = false) (hc : (method == .connect) = false)
    (hte : head.headers.getAll? .transferEncoding = some te)
    (hcl : head.headers.getAll? .contentLength = none) (hv : head.version ≠ .v10)
    (hcod : transferCodings te = some codings) (hne : codings ≠ [])
    (hlast : codings.getLast? ≠ some "chunked") :
    framing method head = .untilClose := by
  rw [framing_fields method head hb hc]
  have hl : (codings.getLast? == some "chunked") = false := by simpa using hlast
  have he : codings.isEmpty = false := by simpa using hne
  simp [framingFields, transferFraming, hte, hcl, hv, hcod, hl, he]

/-- Kind: protocol theorem (RFC 9112 §6.3 rule 8; issue 1480). Says: a response that can have a
body and has neither Transfer-Encoding nor Content-Length has a body that ends when the server
closes the connection. -/
theorem framing_no_fields_untilClose (method : Method) (head : Response.Head)
    (hb : bodyForbidden method head.status.toCode = false) (hc : (method == .connect) = false)
    (hte : head.headers.getAll? .transferEncoding = none)
    (hcl : head.headers.getAll? .contentLength = none) :
    framing method head = .untilClose := by
  rw [framing_fields method head hb hc]
  simp [framingFields, hte, hcl]

/-- Kind: security theorem (request smuggling, RFC 9112 §6.3 rule 3; issue 1480). Says: a
response that can have a body and has both Transfer-Encoding and Content-Length is `invalid`,
so the client refuses it (`Failure.framing`), whatever the values. RFC 9112 permits this: such
a message "ought to be handled as an error". -/
theorem framing_te_cl_invalid (method : Method) (head : Response.Head)
    (te cl : Array Header.Value)
    (hb : bodyForbidden method head.status.toCode = false) (hc : (method == .connect) = false)
    (hte : head.headers.getAll? .transferEncoding = some te)
    (hcl : head.headers.getAll? .contentLength = some cl) :
    framing method head = .invalid := by
  rw [framing_fields method head hb hc]
  simp [framingFields, hte, hcl]

/-- Kind: security theorem (request smuggling). Says: for any request method and status, a
response with both Transfer-Encoding and Content-Length never gets a body length from either
field: not chunked, not a fixed length, not a body read to close.
Does not say: that the codec refuses a 304 with both fields (it does; the `#guard`s run it). -/
theorem framing_te_cl_noLength (method : Method) (head : Response.Head)
    (te cl : Array Header.Value)
    (hte : head.headers.getAll? .transferEncoding = some te)
    (hcl : head.headers.getAll? .contentLength = some cl) :
    framing method head ≠ .chunked ∧ (∀ n, framing method head ≠ .fixed n) ∧
      framing method head ≠ .untilClose := by
  unfold framing
  split
  · simp
  · split
    · simp
    · simp [framingFields, hte, hcl]

/-- Kind: protocol theorem (RFC 9112 §6.3 rules 4 and 8). Says: the client reads a body to
close only for a response that can have a body, has no Content-Length, and has either no
Transfer-Encoding or, in HTTP/1.1, transfer codings whose last one is not chunked. -/
theorem framing_untilClose_cases (method : Method) (head : Response.Head)
    (h : framing method head = .untilClose) :
    bodyForbidden method head.status.toCode = false ∧
      head.headers.getAll? .contentLength = none ∧
      (head.headers.getAll? .transferEncoding = none ∨
        ∃ te codings, head.headers.getAll? .transferEncoding = some te ∧
          transferCodings te = some codings ∧ codings.getLast? ≠ some "chunked" ∧
          head.version ≠ .v10) := by
  unfold framing at h
  split at h
  · cases h
  · rename_i hb
    split at h
    · cases h
    · refine ⟨by simpa using hb, ?_⟩
      unfold framingFields at h
      split at h
      · cases h
      · rename_i te hte hcl
        unfold transferFraming at h
        split at h
        · cases h
        · rename_i hv
          split at h
          · rename_i codings hcod
            split at h
            · cases h
            · rename_i hl
              exact ⟨hcl, .inr ⟨te, codings, hte, hcod, by simpa using hl, hv⟩⟩
          · cases h
      · rename_i cl _ _
        rcases contentLengthFraming_cases cl with e | ⟨n, e⟩ <;> rw [e] at h <;> cases h
      · rename_i hte hcl
        exact ⟨hcl, .inl hte⟩

/-- Kind: protocol theorem (RFC 9112 §6.3 rule 4, §6.1). Says: the client gives a response to
the chunked decoder only when it has Transfer-Encoding codings whose last one is chunked, no
Content-Length, and is not HTTP/1.0. -/
theorem framing_chunked_cases (method : Method) (head : Response.Head)
    (h : framing method head = .chunked) :
    ∃ te codings, head.headers.getAll? .transferEncoding = some te ∧
      transferCodings te = some codings ∧ codings.getLast? = some "chunked" ∧
      head.headers.getAll? .contentLength = none ∧ head.version ≠ .v10 := by
  unfold framing at h
  split at h
  · cases h
  · split at h
    · cases h
    · unfold framingFields at h
      split at h
      · cases h
      · rename_i te hte hcl
        unfold transferFraming at h
        split at h
        · cases h
        · rename_i hv
          split at h
          · rename_i codings hcod
            split at h
            · rename_i hl
              exact ⟨te, codings, hte, hcod, by simpa using hl, hcl, hv⟩
            · split at h <;> cases h
          · cases h
      · rename_i cl _ _
        rcases contentLengthFraming_cases cl with e | ⟨n, e⟩ <;> rw [e] at h <;> cases h
      · cases h

#print axioms framing_te_not_chunked_untilClose
#print axioms framing_no_fields_untilClose
#print axioms framing_te_cl_invalid
#print axioms framing_te_cl_noLength
#print axioms framing_untilClose_cases
#print axioms framing_chunked_cases

/-! ## The rules of RFC 9112 §6.3 on the exchange

Each `#guard` runs `ClientH1.start`, `receive` and `eof` on one response. -/

private def fixtureRequest (method : Method) : Request.Head := {
  method, version := .v11, uri := RequestTarget.parse! "/r"
  headers := ({} : Headers).insert! "Host" "fixture.example" }

private def run (method : Method) (pieces : List ByteArray) (atEnd : Bool := false) :
    ClientH1.Progress :=
  match ClientH1.start (fixtureRequest method) ByteArray.empty with
  | .error e => .failed e
  | .ok (client, _) =>
    let out := pieces.foldl (fun s b => match s with
      | .needBytes c => ClientH1.receive c b | _ => s) (ClientH1.Progress.needBytes client)
    match out with
    | .needBytes c => if atEnd then ClientH1.eof c else out
    | _ => out

private def bodyOf : ClientH1.Progress → Option (Nat × List UInt8)
  | .complete r => some (r.head.status.toCode.toNat, r.body.data.toList)
  | _ => none

private def refused : ClientH1.Progress → Bool
  | .failed (.codec _) => true
  | .failed .framing => true
  | _ => false

-- Rule 1: no body for HEAD, 1xx, 204 and 304, whatever the framing fields say.
#guard bodyOf (run .head ["HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n".toUTF8]) == some (200, [])
#guard bodyOf (run .get ["HTTP/1.1 204 No Content\r\nContent-Length: 4\r\n\r\nabcd".toUTF8]) == some (204, [])
#guard bodyOf (run .get ["HTTP/1.1 304 Not Modified\r\nContent-Length: 4\r\n\r\n".toUTF8]) == some (304, [])
#guard bodyOf (run .get ["HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nx".toUTF8]) ==
  some (200, [120])
-- Rule 3: Transfer-Encoding with Content-Length is refused (smuggling), in either order.
#guard refused (run .get ["HTTP/1.1 200 OK\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n".toUTF8])
#guard refused (run .get ["HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\nContent-Length: 4\r\n\r\n".toUTF8])
-- Two Transfer-Encoding fields are refused.
#guard refused (run .get ["HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n".toUTF8])
-- Rule 5: differing Content-Length values are refused, as fields or as a list.
#guard refused (run .get ["HTTP/1.1 200 OK\r\nContent-Length: 4\r\nContent-Length: 5\r\n\r\nabcd".toUTF8])
#guard refused (run .get ["HTTP/1.1 200 OK\r\nContent-Length: 4, 5\r\n\r\nabcd".toUTF8])
-- Rule 6: Content-Length ends the body; bytes after it are not body.
#guard bodyOf (run .get ["HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nabcd".toUTF8]) == some (200, [97, 98])
-- Rule 4: the last transfer coding is not chunked: read to close, in the buffered path
-- (formerly the expected failure `te-not-chunked-read-to-close`, issue 1480).
#guard bodyOf (run .get ["HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nabcd".toUTF8] true) ==
  some (200, [97, 98, 99, 100])
#guard bodyOf (run .get ["HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked, gzip\r\n\r\nab".toUTF8,
  "cd".toUTF8] true) == some (200, [97, 98, 99, 100])
#guard bodyOf (run .get ["HTTP/1.1 200 OK\r\nTransfer-Enc".toUTF8, "oding: Gzip;q=1\r\n\r\na".toUTF8,
  "bcd".toUTF8] true) == some (200, [97, 98, 99, 100])
-- An interim response before a body read to close.
#guard bodyOf (run .get ["HTTP/1.1 103 Early Hints\r\n\r\nHTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nab".toUTF8]
  true) == some (200, [97, 98])
-- The body is complete only at the close of the connection: no read completes it.
#guard match run .get ["HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nabcd".toUTF8] with
  | .needBytes _ => true | _ => false
-- The last coding is chunked after another coding: the chunked decoder.
#guard bodyOf (run .get ["HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n2\r\nab\r\n0\r\n\r\n".toUTF8]) ==
  some (200, [97, 98])
-- Rule 1 before rule 4: HEAD and 304 have no body.
#guard bodyOf (run .head ["HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\n".toUTF8]) == some (200, [])
#guard bodyOf (run .get ["HTTP/1.1 304 Not Modified\r\nTransfer-Encoding: gzip\r\n\r\n".toUTF8]) ==
  some (304, [])
-- Rule 3 for a coding other than chunked: Transfer-Encoding with Content-Length is refused.
#guard refused (run .get ["HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\nContent-Length: 4\r\n\r\nabcd".toUTF8] true)
-- §6.1: Transfer-Encoding in HTTP/1.0 is refused, also for a coding other than chunked.
#guard refused (run .get ["HTTP/1.0 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nabcd".toUTF8] true)
-- A body read to close counts against the body limit.
#guard match (match ClientH1.start (fixtureRequest .get) ByteArray.empty {maxBodyBytes := 3} with
    | .ok (client, _) => ClientH1.receive client
        "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nabcd".toUTF8
    | .error e => .failed e) with
  | .failed .bodyLimit => true | _ => false
-- Rule 8: no framing field: read to close.
#guard bodyOf (run .get ["HTTP/1.1 200 OK\r\nConnection: close\r\n\r\nabcd".toUTF8] true) == some (200, [97, 98, 99, 100])
-- RFC 9112 §6.1: Transfer-Encoding in an HTTP/1.0 response: framing is faulty; refused.
#guard bodyOf (run .get ["HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4\r\nabcd\r\n0\r\n\r\n".toUTF8] true) == none

/-! ## The native wire: Host and field values

`ClientH1Wire.startJson` on policy wires: one `Host` field (the URL's host and port), a `Host`
field of the wire refused, a value with CR LF refused. -/

private def wireJson (headers : String) (url : String := "http://example.test:8080/a?b") : String :=
  "{\"id\":1,\"method\":\"GET\",\"url\":\"" ++ url ++ "\",\"headers\":" ++ headers ++
    ",\"address\":\"93.184.216.34\",\"port\":8080}"

private def wireText (headers : String) : String :=
  String.fromUTF8! (ClientH1Wire.startJson (wireJson headers) 1000).bytes

#guard (wireText "[[\"Accept\",\"*/*\"]]").startsWith "GET /a?b HTTP/1.1\r\nHost: example.test:8080\r\n"
#guard ((wireText "[[\"Accept\",\"*/*\"]]").splitOn "Host:").length == 2
#guard (ClientH1Wire.startJson (wireJson "[[\"host\",\"other.test\"]]") 1000).metadata ==
  "{\"error\":\"HTTP policy wire supplied a Host header\"}"
#guard (ClientH1Wire.startJson (wireJson "[[\"X-A\",\"a\\r\\nX-B: b\"]]") 1000).metadata ==
  "{\"error\":\"invalid HTTP header value\"}"
#guard (ClientH1Wire.startJson (wireJson "[[\"X A\",\"a\"]]") 1000).metadata ==
  "{\"error\":\"invalid HTTP header name\"}"

/-! ## The streaming path: a body read to close -/

/-- Drive the streaming exchange over `reads`, then EOF; collect the head status and body. -/
private def streamRun (reads : List ByteArray) : Option (Nat × List UInt8) :=
  let rec go : Nat → ClientH1.StreamProgress → List ByteArray → Option Nat → ByteArray →
      Option (Nat × List UInt8)
    | 0, _, _, _, _ => none
    | fuel + 1, .needBytes input, bytes :: rest, seen, body =>
      go fuel (ClientH1.receiveStream input bytes) rest seen body
    | fuel + 1, .needBytes input, [], seen, body => go fuel (ClientH1.eofStream input) [] seen body
    | fuel + 1, .headers head next, rest, none, body =>
      go fuel (ClientH1.resumeStream next) rest (some head.status.toCode.toNat) body
    | fuel + 1, .body bytes next, rest, some status, body =>
      go fuel (ClientH1.resumeStream next) rest (some status) (body ++ bytes)
    | _, .complete, [], some status, body => some (status, body.data.toList)
    | _, _, _, _, _ => none
  match ClientH1.startStream (fixtureRequest .get) ByteArray.empty with
  | .ok (input, _) => go (reads.length * 4 + 8) (.needBytes input) reads none ByteArray.empty
  | .error _ => none

#guard streamRun ["HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nab".toUTF8, "cd".toUTF8] ==
  some (200, [97, 98, 99, 100])
#guard streamRun ["HTTP/1.1 200 OK\r\n\r\n".toUTF8, "abcd".toUTF8] == some (200, [97, 98, 99, 100])
#guard streamRun ["HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\nContent-Length: 4\r\n\r\nabcd".toUTF8] ==
  none
#guard streamRun ["HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nab".toUTF8] == some (200, [97, 98])

/-! ## Expected failures

A case here is a rule of https://github.com/danbri/factoidal-core/issues/1480 that the code does
not meet today. `expectedFailures` lists each case with its issue and whether the rule holds.
The `#guard` below fails the build when a listed rule starts to hold: then move the case to the
guards above as a plain assertion and update the issue. The list is empty: the former case
`te-not-chunked-read-to-close` (RFC 9112 §6.3 rule 4) holds and is a plain assertion above. -/

/-- Each case: its name, the issue, and whether the rule holds today. -/
def expectedFailures : List (String × String × Bool) := []

#guard expectedFailures.all (fun (_, _, holds) => !holds)

end L4Factoidal.HTTP.ClientH1Theorems
