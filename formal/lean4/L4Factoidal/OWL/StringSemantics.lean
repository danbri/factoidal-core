/-
OWL 2 Structural Specification §§4.3 and 5.7 (second edition).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
rdf:PlainLiteral (second edition), §§2–3.
https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/
XSD 1.1 Part 2 §3.3.1, with the XML 1.0 character repertoire.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#string

Lexical mappings and value spaces for xsd:string and rdf:PlainLiteral.
The BCP 47 grammar is a parameter. Derived string types, constraining
facets, syntactic recognition and implementation choices about rejecting
unregistered tags are separate questions.
-/
import L4Factoidal.OWL.DirectExpressions

namespace L4Factoidal.OWL.DS.Strings
open L4Factoidal.RDF

/-- XML 1.0 (fifth edition) §2.2 production [2] Char.
https://www.w3.org/TR/2008/REC-xml-20081126/#charsets -/
def XmlChar (c : Char) : Prop :=
  let n := c.toNat
  n = 9 ∨ n = 10 ∨ n = 13 ∨ (0x20 ≤ n ∧ n ≤ 0xd7ff) ∨
    (0xe000 ≤ n ∧ n ≤ 0xfffd) ∨ (0x10000 ≤ n ∧ n ≤ 0x10ffff)

instance (c : Char) : Decidable (XmlChar c) := by unfold XmlChar; infer_instance

/-- Identity of strings compares code points in order, without Unicode
normalisation, case folding or whitespace processing. -/
def Text (s : String) : Prop := ∀ c ∈ s.toList, XmlChar c

instance (s : String) : Decidable (Text s) := by unfold Text; infer_instance

/-- Supply the BCP 47 langtag production, including well-formed tags with
unregistered subtags. These are the properties of that ASCII grammar used
here. Lean's String.toLower lowercases ASCII letters. -/
structure Tags where
  langtag : String → Prop
  nonempty : ∀ {t}, langtag t → t ≠ ""
  noAt : ∀ {t}, langtag t → '@' ∉ t.toList
  lower : ∀ {t}, langtag t → langtag t.toLower

/-- Ambient carrier. Membership in a value space constrains the strings
and ensures that any tag is in its lowercase spelling. -/
inductive Value where
  | text (s : String)
  | tagged (s tag : String)
  deriving DecidableEq

/-- Graph of the two lexical mappings. Arbitrarily many @ characters
can occur in the content. The final @ separates the optional tag. -/
def Lex (T : Tags) (dt : WfIri) (form : String) (x : Value) : Prop :=
  (dt = xsdString ∧ Text form ∧ x = .text form) ∨
  (dt = rdfPlainLiteral ∧ ∃ s t, Text s ∧ (t = "" ∨ T.langtag t) ∧
    form = s ++ "@" ++ t ∧ x = if t = "" then .text s else .tagged s t.toLower)

private theorem suffix (s t : String) (h : '@' ∉ t.toList) :
    (s ++ "@" ++ t).toList.reverse.takeWhile (· != '@') = t.toList.reverse := by
  have ok : ∀ c ∈ t.toList.reverse, (c != '@') = true := by
    intro c hc
    exact bne_iff_ne.mpr (fun e => h (e ▸ List.mem_reverse.mp hc))
  have atSign : "@".toList = ['@'] := rfl
  simp only [String.toList_append, List.reverse_append, List.takeWhile_append_of_pos ok]
  simp [atSign]

theorem split_unique {s t u v : String} (ht : '@' ∉ t.toList) (hv : '@' ∉ v.toList)
    (h : s ++ "@" ++ t = u ++ "@" ++ v) : s = u ∧ t = v := by
  have same : t = v := by
    apply String.toList_injective
    apply List.reverse_inj.mp
    rw [← suffix s t ht, ← suffix u v hv, h]
  subst v
  exact ⟨(String.append_left_inj "@").mp ((String.append_left_inj t).mp h), rfl⟩

private theorem noAt {T : Tags} {t : String} (h : t = "" ∨ T.langtag t) :
    '@' ∉ t.toList := by
  rcases h with rfl | h
  · decide
  · exact T.noAt h

theorem Lex.functional {T : Tags} {dt : WfIri} {s : String} {x y : Value}
    (hx : Lex T dt s x) (hy : Lex T dt s y) : x = y := by
  have diff : xsdString ≠ rdfPlainLiteral := by decide
  rcases hx with ⟨rfl, _, rfl⟩ | ⟨rfl, a, b, _, hb, rfl, rfl⟩
  · rcases hy with ⟨_, _, rfl⟩ | ⟨e, _⟩
    · rfl
    · exact False.elim (diff e)
  · rcases hy with ⟨e, _⟩ | ⟨_, c, d, _, hd, eq, rfl⟩
    · exact False.elim (diff e.symm)
    · obtain ⟨rfl, rfl⟩ := split_unique (noAt hb) (noAt hd) eq
      rfl

/-- The two lexical mappings are surjective onto their respective spaces.
For tags, every admissible spelling contributes the lowercase pair. -/
def Space (T : Tags) (dt : WfIri) (x : Value) : Prop := ∃ s, Lex T dt s x

namespace Space
variable {T : Tags} {s t : String} {x : Value}

theorem text (hs : Text s) : Space T rdfPlainLiteral (.text s) :=
  ⟨s ++ "@", .inr ⟨rfl, s, "", hs, .inl rfl, String.append_empty.symm, rfl⟩⟩

theorem tagged (hs : Text s) (ht : T.langtag t) :
    Space T rdfPlainLiteral (.tagged s t.toLower) :=
  ⟨s ++ "@" ++ t, .inr ⟨rfl, s, t, hs, .inr ht, rfl, (if_neg (T.nonempty ht)).symm⟩⟩

theorem string_iff :
    Space T xsdString x ↔ ∃ u, Text u ∧ x = .text u := by
  constructor
  · rintro ⟨u, ⟨_, hu⟩ | ⟨e, _⟩⟩
    · exact ⟨u, hu⟩
    · exact False.elim ((by decide : xsdString ≠ rdfPlainLiteral) e)
  · rintro ⟨u, hu⟩
    exact ⟨u, .inl ⟨rfl, hu⟩⟩

/-- The range of the lexical mapping is exactly strings and pairs with
lowercase tags. The tag grammar is closed under ASCII lowercasing. -/
theorem plain_iff :
    Space T rdfPlainLiteral x ↔
    (∃ u, Text u ∧ x = .text u) ∨
    (∃ u t, Text u ∧ T.langtag t ∧ x = .tagged u t.toLower) := by
  constructor
  · rintro ⟨_, ⟨e, _⟩ | ⟨_, u, t, hu, ht, _, rfl⟩⟩
    · exact False.elim ((by decide : rdfPlainLiteral ≠ xsdString) e)
    · rcases ht with rfl | h
      · exact .inl ⟨u, hu, rfl⟩
      · exact .inr ⟨u, t, hu, h, if_neg (T.nonempty h)⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, t, hu, ht, rfl⟩)
    · exact text hu
    · exact tagged hu ht

theorem tag_mem (h : Space T rdfPlainLiteral (.tagged s t)) : T.langtag t := by
  rcases plain_iff.mp h with ⟨_, _, e⟩ | ⟨_, _, _, ht, e⟩
  · contradiction
  · cases e
    exact T.lower ht

end Space

/-- This law constrains only two datatypes of a possibly larger map.
The common encoding is injective on the larger value space. It places
no constraints on the encoding of ill-formed strings or pairs. -/
structure Laws {V : Type} (D : DatatypeMap V) where
  tags : Tags
  encode : Value → V
  injective : ∀ {x y}, Space tags rdfPlainLiteral x → Space tags rdfPlainLiteral y →
    encode x = encode y → x = y
  lexical : ∀ {dt s v}, dt = xsdString ∨ dt = rdfPlainLiteral →
    (D.lexical dt s = some v ↔ ∃ x, Lex tags dt s x ∧ encode x = v)
  space : ∀ {dt v}, dt = xsdString ∨ dt = rdfPlainLiteral →
    (D.space dt v ↔ ∃ x, Space tags dt x ∧ encode x = v)

/-- An explicit typed rdf:PlainLiteral with the given lexical form. -/
def typed (form : String) : WfLiteral := ⟨⟨form, rdfPlainLiteral, none, none⟩, rfl⟩

/-- OWL 2 §5.7 expansion of the abbreviation without a language tag. -/
def plain (s : String) : WfLiteral := typed (s ++ "@")

/-- A typed literal may retain a mixed-case tag in its lexical form. -/
def tagged (s t : String) : WfLiteral := typed (s ++ "@" ++ t)

namespace Laws
variable {V : Type} {D : DatatypeMap V} (L : Laws D) {s t u w : String}

theorem value_string (hs : Text s) :
    D.value (Literal.string s) = some (L.encode (.text s)) :=
  (L.lexical (dt := xsdString) (s := s) (.inl rfl)).mpr
    ⟨_, .inl ⟨rfl, hs, rfl⟩, rfl⟩

theorem value_plain (hs : Text s) :
    D.value (plain s) = some (L.encode (.text s)) :=
  (L.lexical (dt := rdfPlainLiteral) (s := s ++ "@") (.inr rfl)).mpr
    ⟨_, .inr ⟨rfl, s, "", hs, .inl rfl, String.append_empty.symm, rfl⟩, rfl⟩

theorem value_tagged (hs : Text s) (ht : L.tags.langtag t) :
    D.value (tagged s t) = some (L.encode (.tagged s t.toLower)) :=
  (L.lexical (dt := rdfPlainLiteral) (s := s ++ "@" ++ t) (.inr rfl)).mpr
    ⟨_, .inr ⟨rfl, s, t, hs, .inr ht, rfl, (if_neg (L.tags.nonempty ht)).symm⟩, rfl⟩

variable {Obj Data : Type} {v : Vocabulary D} (I : Interpretation v Obj Data)

theorem literal_eq_iff {a b : WfLiteral} {x y : Value}
    (ha : D.value a = some (L.encode x)) (hb : D.value b = some (L.encode y))
    (hx : Space L.tags rdfPlainLiteral x) (hy : Space L.tags rdfPlainLiteral y) :
    I.literal a = I.literal b ↔ x = y := by
  rw [I.literal_of_value ha, I.literal_of_value hb]
  exact ⟨fun e => L.injective hx hy (I.injective (DatatypeMap.value_mem ha)
    (DatatypeMap.value_mem hb) e), fun e => e ▸ rfl⟩

include L in
theorem literal_plain_iff (hs : Text s) (ht : Text t) :
    I.literal (plain s) = I.literal (plain t) ↔ s = t := by
  rw [L.literal_eq_iff I (L.value_plain hs) (L.value_plain ht) (.text hs) (.text ht),
    Value.text.injEq]

include L in
theorem literal_string_iff (hs : Text s) (ht : Text t) :
    I.literal (Literal.string s) = I.literal (Literal.string t) ↔ s = t := by
  rw [L.literal_eq_iff I (L.value_string hs) (L.value_string ht) (.text hs) (.text ht),
    Value.text.injEq]

include L in
theorem literal_string_plain_iff (hs : Text s) (ht : Text t) :
    I.literal (Literal.string s) = I.literal (plain t) ↔ s = t := by
  rw [L.literal_eq_iff I (L.value_string hs) (L.value_plain ht) (.text hs) (.text ht),
    Value.text.injEq]

theorem literal_tagged_iff (hs : Text s) (ht : L.tags.langtag t)
    (hu : Text u) (hw : L.tags.langtag w) :
    I.literal (tagged s t) = I.literal (tagged u w) ↔ s = u ∧ t.toLower = w.toLower := by
  rw [L.literal_eq_iff I (L.value_tagged hs ht) (L.value_tagged hu hw)
    (.tagged hs ht) (.tagged hu hw), Value.tagged.injEq]

theorem literal_tagged_ne_plain (hs : Text s) (ht : L.tags.langtag t) (hu : Text u) :
    I.literal (tagged s t) ≠ I.literal (plain u) := by
  intro e
  cases (L.literal_eq_iff I (L.value_tagged hs ht) (L.value_plain hu)
    (.tagged hs ht) (.text hu)).mp e

include L in
theorem plain_mem_string (hs : Text s) : I.datatype xsdString (I.literal (plain s)) := by
  have h : D.space xsdString (L.encode (.text s)) := DatatypeMap.value_mem (L.value_string hs)
  exact (I.agrees _ (D.space_name h) _).mpr ⟨_, h, (I.literal_of_value (L.value_plain hs)).symm⟩

include L in
theorem string_sub_plain {y : Data} (h : I.datatype xsdString y) :
    I.datatype rdfPlainLiteral y := by
  have named := D.space_name (DatatypeMap.value_mem (L.value_string (s := "") (by decide)))
  obtain ⟨x, hx, rfl⟩ := (I.agrees xsdString named _).mp h
  obtain ⟨a, ha, rfl⟩ := (L.space (.inl rfl)).mp hx
  have hp : D.space rdfPlainLiteral (L.encode a) :=
    (L.space (.inr rfl)).mpr ⟨a, Space.plain_iff.mpr (.inl (Space.string_iff.mp ha)), rfl⟩
  exact (I.agrees _ (D.space_name hp) _).mpr ⟨_, hp, rfl⟩

theorem tagged_not_string (hs : Text s) (ht : L.tags.langtag t) :
    ¬ I.datatype xsdString (I.literal (tagged s t)) := by
  intro h
  have named := D.space_name (DatatypeMap.value_mem (L.value_string hs))
  obtain ⟨x, hx, e⟩ := (I.agrees xsdString named _).mp h
  obtain ⟨a, ha, rfl⟩ := (L.space (.inl rfl)).mp hx
  obtain ⟨u, hu, rfl⟩ := Space.string_iff.mp ha
  have v := L.value_tagged hs ht
  rw [I.literal_of_value v] at e
  cases L.injective (.text hu) (.tagged hs ht) (I.injective hx (DatatypeMap.value_mem v) e)

end Laws

/-- The lexical space of a typed PlainLiteral requires a delimiter. -/
theorem Laws.no_delimiter {V : Type} {D : DatatypeMap V} (L : Laws D) {form : String}
    (h : '@' ∉ form.toList) : D.value (typed form) = none := by
  change D.lexical rdfPlainLiteral form = none
  cases e : D.lexical rdfPlainLiteral form with
  | none => rfl
  | some v =>
    obtain ⟨x, lex, _⟩ := (L.lexical (.inr rfl)).mp e
    rcases lex with ⟨eq, _⟩ | ⟨_, s, t, _, _, rfl, _⟩
    · exact False.elim ((by decide : rdfPlainLiteral ≠ xsdString) eq)
    · have atSign : "@".toList = ['@'] := rfl
      simp [atSign] at h

/-- When the suffix contains no @ it is forced to be the entire tag. -/
theorem Laws.invalid_tag {V : Type} {D : DatatypeMap V} (L : Laws D) {s t : String}
    (ht : '@' ∉ t.toList) (hne : t ≠ "") (bad : ¬ L.tags.langtag t) :
    D.value (tagged s t) = none := by
  change D.lexical rdfPlainLiteral (s ++ "@" ++ t) = none
  cases e : D.lexical rdfPlainLiteral (s ++ "@" ++ t) with
  | none => rfl
  | some v =>
    obtain ⟨x, lex, _⟩ := (L.lexical (.inr rfl)).mp e
    rcases lex with ⟨eq, _⟩ | ⟨_, a, b, _, hb, eq, _⟩
    · exact False.elim ((by decide : rdfPlainLiteral ≠ xsdString) eq)
    · obtain ⟨rfl, rfl⟩ := split_unique ht (noAt hb) eq
      exact False.elim (hb.elim hne bad)

section Witness
open scoped Classical

private noncomputable def denotation (T : Tags) (dt : WfIri) (s : String) : Option Value :=
  if h : ∃ x, Lex T dt s x then some h.choose else none

private theorem denotation_iff {T : Tags} {dt : WfIri} {s : String} {v : Value} :
    denotation T dt s = some v ↔ Lex T dt s v := by
  unfold denotation
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hv => h.choose_spec.functional hv⟩
  next h => exact ⟨(fun e => nomatch e), fun hv => False.elim (h ⟨v, hv⟩)⟩

/-- A map witnessing consistency of just these lexical and value-space
requirements for any supplied tag grammar. It has no facet spaces. -/
noncomputable def witness (T : Tags) : DatatypeMap Value where
  names dt := dt = xsdString ∨ dt = rdfPlainLiteral
  space := Space T
  lexical := denotation T
  facetSpace _ _ _ := False
  facet _ _ _ := False
  excludesLiteral := by decide
  space_name := by
    rintro _ _ ⟨_, ⟨e, _⟩ | ⟨e, _⟩⟩
    · exact .inl e
    · exact .inr e
  lexical_mem h := ⟨_, denotation_iff.mp h⟩
  facet_name h := False.elim h

noncomputable def witnessLaws (T : Tags) : Laws (witness T) where
  tags := T
  encode := id
  injective _ _ e := e
  lexical := by
    intro dt s v _
    change denotation T dt s = some v ↔ _
    simp [denotation_iff]
  space := by
    intro dt v _
    change Space T dt v ↔ _
    simp

end Witness

#print axioms Lex.functional
#print axioms Space.plain_iff
#print axioms Laws.literal_string_plain_iff
#print axioms Laws.literal_tagged_iff
#print axioms Laws.plain_mem_string
#print axioms Laws.string_sub_plain
#print axioms Laws.tagged_not_string
#print axioms witnessLaws

end L4Factoidal.OWL.DS.Strings
