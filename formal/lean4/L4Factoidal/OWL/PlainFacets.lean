/-
OWL 2 Structural Specification (2012) §4.3, rdf:PlainLiteral (2012) §3,
and RFC 4647 §§2.1, 3.3.1–2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Strings
https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/
https://www.rfc-editor.org/rfc/rfc4647#section-3.3.2

OWL 2 admits basic ranges. This restricts the grammar of the argument
independently of the filtering policy. The rdf:PlainLiteral facet table
calls for extended filtering, yet the following example excludes
de-latn-de for de-DE. Both readings are made explicit below.
-/
import L4Factoidal.OWL.UriSemantics

namespace L4Factoidal.OWL.DS.PlainFacets
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

def langRange : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#langRange", rfl⟩

private abbrev Alpha (c : Char) : Prop :=
  (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)

private abbrev Alnum (c : Char) : Prop :=
  Alpha c ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57)

private abbrev Subtag (p : Char → Prop) (cs : List Char) : Prop :=
  1 ≤ cs.length ∧ cs.length ≤ 8 ∧ ∀ c ∈ cs, p c

private def Grammar : List (List Char) → Prop
  | [] => False
  | first :: rest => Subtag Alpha first ∧ ∀ cs ∈ rest, Subtag Alnum cs

private instance (xs : List (List Char)) : Decidable (Grammar xs) := by
  cases xs <;> unfold Grammar <;> infer_instance

/-- RFC 4647 §2.1. An asterisk can only be the entire range.
The primary subtag is alphabetic and later subtags may include digits. -/
def Basic (r : String) : Prop := r = "*" ∨ Grammar (r.toList.splitOn '-')

instance (r : String) : Decidable (Basic r) := by unfold Basic; infer_instance

theorem star : Basic "*" := .inl rfl

private theorem chars {parts : List (List Char)}
    (all : ∀ cs ∈ parts, ∀ c ∈ cs, Alnum c) :
    ∀ c ∈ ['-'].intercalate parts, Strings.XmlChar c := by
  induction parts with
  | nil => simp
  | cons first rest ih =>
    have firstOK : ∀ c ∈ first, Strings.XmlChar c := by
      intro c hc
      have a := all first (.head _) c hc
      unfold Alnum Alpha at a
      unfold Strings.XmlChar
      omega
    cases rest with
    | nil => simpa using firstOK
    | cons second tail =>
      rw [List.intercalate_cons_cons, List.append_assoc]
      intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact firstOK c h
      rcases List.mem_append.mp h with sep | more
      · have e : c = '-' := List.mem_singleton.mp sep
        subst c
        decide
      exact ih (fun cs hs => all cs (.tail _ hs)) c more

theorem text {r : String} (h : Basic r) : Strings.Text r := by
  rcases h with rfl | h
  · decide
  unfold Strings.Text
  rw [← List.intercalate_splitOn (xs := r.toList) '-']
  apply chars
  cases eq : r.toList.splitOn '-' with
  | nil => simp
  | cons first rest =>
    rw [eq] at h
    intro cs hc c hmem
    rcases List.mem_cons.mp hc with rfl | tail
    · exact .inl (h.1.2.2 c hmem)
    exact (h.2 cs tail).2.2 c hmem

inductive Filtering where
  | basic
  | extended
  deriving DecidableEq

/-- RFC 4647 §3.3 on the remaining subtags after a matching primary.
A match advances both sequences, including at a singleton. Only extended
filtering permits skipping a mismatched tag subtag, and even then a
singleton such as x or a digit blocks the search. Basic ranges never
have an internal wildcard. -/
inductive Tail (mode : Filtering) : List (List Char) → List (List Char) → Prop where
  | done {ts} : Tail mode [] ts
  | hit {r rs ts} : Tail mode rs ts → Tail mode (r :: rs) (r :: ts)
  | skip {r t rs ts} : mode = .extended → r ≠ t → t.length ≠ 1 →
      Tail mode (r :: rs) ts → Tail mode (r :: rs) (t :: ts)

private def parts (s : String) := (s.toList.map Char.toLower).splitOn '-'

/-- Compare a basic range to a language tag, ignoring ASCII case.
Basic range syntax is imposed by the facet. The tag is drawn from
the value space of rdf:PlainLiteral. -/
def Match (mode : Filtering) (r tag : String) : Prop :=
  r = "*" ∨ match parts r, parts tag with
    | a :: rs, b :: ts => a = b ∧ Tail mode rs ts
    | _, _ => False

theorem Match.extended {r tag : String} (h : Match .basic r tag) : Match .extended r tag := by
  have includeTail {rs ts} (t : Tail .basic rs ts) : Tail .extended rs ts := by
    induction t with
    | done => exact .done
    | hit _ ih => exact .hit ih
    | skip e _ _ _ _ => contradiction
  apply h.imp_right
  cases parts r <;> cases parts tag <;> simp only <;> try exact id
  exact fun a => ⟨a.1, includeTail a.2⟩

def content : Strings.Value → String
  | .text s | .tagged s _ => s

variable {A : Type}

/-- The length and pattern facets inspect only the string component.
Only pairs have a language tag, even for the wildcard range. -/
def test (patterns : AnyUri.Patterns) (mode : Filtering) (n : Nat → A) (text : String → A)
    (f : WfIri) (b : A) (v : Strings.Value) : Prop :=
  (∃ k, n k = b ∧ LengthFacet.test f k (content v).length) ∨
  (f = Pattern.iri ∧ ∃ r, patterns.legal r ∧ text r = b ∧ patterns.accepts r (content v)) ∨
  (f = langRange ∧ ∃ r, Basic r ∧ text r = b ∧ ∃ s tag, v = .tagged s tag ∧ Match mode r tag)

variable (patterns : AnyUri.Patterns) (mode : Filtering) (n : Nat → A) (text : String → A)

theorem not_bound {f : WfIri} {b : A} {v : Strings.Value}
    (h : test patterns mode n text f b v) : ¬ Bound f.val := by
  rcases h with ⟨_, _, length⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rcases LengthFacet.name length with eq | eq | eq <;> rw [eq] <;> decide
  · decide
  · decide

theorem langRange_iff {b : A} {v : Strings.Value} :
    test patterns mode n text langRange b v ↔
      ∃ r, Basic r ∧ text r = b ∧ ∃ s tag, v = .tagged s tag ∧ Match mode r tag := by
  constructor
  · rintro (⟨_, _, length⟩ | ⟨eq, _⟩ | ⟨_, h⟩)
    · exact ((by decide : ¬ Length langRange.val) (LengthFacet.name length)).elim
    · exact ((by decide : langRange ≠ Pattern.iri) eq).elim
    · exact h
  · exact fun h => .inr (.inr ⟨rfl, h⟩)

theorem wildcard (s tag : String) :
    test patterns mode n text langRange (text "*") (.tagged s tag) ∧
    ¬ test patterns mode n text langRange (text "*") (.text s) := by
  rw [langRange_iff, langRange_iff]
  refine ⟨⟨"*", star, rfl, s, tag, rfl, .inl rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, _, eq, _⟩
  contradiction

theorem length_control :
    test patterns mode n text ⟨xsd "length", rfl⟩ (n 3) (.text "abc") ∧
    test patterns mode n text ⟨xsd "length", rfl⟩ (n 3) (.tagged "abc" "de") :=
  ⟨.inl ⟨3, rfl, .inl ⟨rfl, rfl⟩⟩, .inl ⟨3, rfl, .inl ⟨rfl, rfl⟩⟩⟩

theorem basic_controls :
    Basic "de-DE" ∧ Basic "en-1996" ∧ ¬ Basic "de-*-DE" ∧
    ¬ Basic "1-en" ∧ ¬ Basic "de-" ∧ ¬ Basic "en-123456789" := by decide +kernel

/-- The table and the subsequent example of rdf:PlainLiteral §3 disagree. -/
theorem example_difference :
    Match .extended "de-DE" "de-latn-de" ∧ ¬ Match .basic "de-DE" "de-latn-de" := by
  unfold Match
  rw [show parts "de-DE" = [['d','e'],['d','e']] by decide +kernel,
      show parts "de-latn-de" = [['d','e'],['l','a','t','n'],['d','e']] by decide +kernel]
  refine ⟨.inr ⟨rfl, .skip rfl (by decide) (by decide) (.hit .done)⟩, ?_⟩
  rintro (eq | h)
  · exact (by decide : "de-DE" ≠ "*") eq
  have t : Tail .basic [['d','e']] [['l','a','t','n'],['d','e']] := h.2
  cases t with
  | skip eq _ _ _ => contradiction

theorem singleton_control :
    Match .extended "de-x" "de-x-de" ∧ ¬ Match .extended "de-DE" "de-x-de" := by
  unfold Match
  rw [show parts "de-x" = [['d','e'],['x']] by decide +kernel,
      show parts "de-DE" = [['d','e'],['d','e']] by decide +kernel,
      show parts "de-x-de" = [['d','e'],['x'],['d','e']] by decide +kernel]
  refine ⟨.inr ⟨rfl, .hit .done⟩, ?_⟩
  rintro (eq | h)
  · exact (by decide : "de-DE" ≠ "*") eq
  have t : Tail .extended [['d','e']] [['x'],['d','e']] := h.2
  cases t with
  | skip _ _ one _ => exact one rfl

#print axioms text
#print axioms Match.extended
#print axioms not_bound
#print axioms wildcard
#print axioms length_control
#print axioms basic_controls
#print axioms example_difference
#print axioms singleton_control

end L4Factoidal.OWL.DS.PlainFacets
