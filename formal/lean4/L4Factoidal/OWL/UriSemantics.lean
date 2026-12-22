/-
OWL 2 Structural Specification §4.6, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#IRIs_2
XSD 1.1 Part 2 §§1.3, 3.3.17, 4.1.4 and 4.3.1–4, 5 April 2012.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#anyURI

For the XML 1.0 choice of Char, the lexical and value spaces are
copies of Strings.Text. The lexical mapping preserves every character.
The whiteSpace facet concerns pre-lexical processing in XML Schema
validation. Neither base resolution nor RFC 3987 validation applies
to these forms. A sum in the combined map keeps URI values disjoint
from xsd:string, including when their spellings are identical.
-/
import L4Factoidal.OWL.DatatypeFamily
import L4Factoidal.OWL.PatternSemantics

namespace L4Factoidal.OWL.DS.AnyUri
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

def iri : WfIri := ⟨xsd "anyURI",rfl⟩

/-- Supply the XSD regular-expression grammar and its language
(XSD 1.1 Part 2, Appendix G). The first argument of accepts is the
expression. Only legal expressions serve as constraining values.
These obligations alone do not characterise the XSD grammar. -/
structure Patterns where
  legal : String → Prop
  accepts : String → String → Prop
  text : ∀ {s}, legal s → Strings.Text s
  inhabited : ∃ s, legal s

variable {A : Type}

/-- The ambient carrier A supplies nonnegative integers and strings
as facet arguments. The length of a URI counts XML characters. -/
def family (n : Nat → A) (text : String → A) (p : Patterns) : DatatypeMap.Family A String where
  names u := u = iri
  space u s := u = iri ∧ Strings.Text s
  lexical u s := if u = iri ∧ Strings.Text s then some s else none
  facetSpace u f b := u = iri ∧
    ((Length f.val ∧ ∃ k, n k = b) ∨
      (f = Pattern.iri ∧ ∃ r, p.legal r ∧ text r = b))
  facet f b s := (∃ k, n k = b ∧ LengthFacet.test f k s.length) ∨
    (f = Pattern.iri ∧ ∃ r, p.legal r ∧ text r = b ∧ p.accepts r s)
  excludesLiteral := by decide
  space_name h := h.1
  lexical_mem := by
    intro u s x h
    split at h
    · cases h
      assumption
    · contradiction
  facet_name h := h.1

variable (n : Nat → A) (text : String → A) (p : Patterns)

theorem value_iff (s : String) : (family n text p).space iri s ↔ Strings.Text s :=
  and_iff_right rfl

theorem lexical_iff (u : WfIri) (s x : String) :
    (family n text p).lexical u s = some x ↔ u = iri ∧ Strings.Text s ∧ s = x := by
  simp [family,and_assoc]

theorem identity {s : String} (hs : Strings.Text s) :
    (family n text p).lexical iri s = some s :=
  (lexical_iff n text p _ _ _).mpr ⟨rfl,hs,rfl⟩

theorem image (u : WfIri) (x : String) :
    (∃ s, (family n text p).lexical u s = some x) ↔ (family n text p).space u x := by
  constructor
  · rintro ⟨_,h⟩
    exact (family n text p).lexical_mem h
  · rintro ⟨rfl,hx⟩
    exact ⟨x,identity n text p hx⟩

theorem injective {s t x : String} (hs : (family n text p).lexical iri s = some x)
    (ht : (family n text p).lexical iri t = some x) : s = t :=
  ((lexical_iff n text p _ _ _).mp hs).2.2.trans ((lexical_iff n text p _ _ _).mp ht).2.2.symm

theorem normative (f : WfIri) :
    Struct.DL.NormativeFacet iri f ↔ Length f.val ∨ f = Pattern.iri := by
  constructor
  · rintro (⟨h,_⟩ | ⟨_,h⟩ | ⟨h,_⟩ | ⟨h,_⟩)
    · exact False.elim ((by decide :
        ¬ (RealFamily iri.val ∨ Floating iri.val ∨ Instant iri.val)) h)
    · exact h.imp_right fun eq => Subtype.ext eq
    · exact False.elim ((by decide : iri.val ≠ rdfPlainLiteral.val) h)
    · exact False.elim ((by decide : ¬ Binary iri.val) h)
  · intro h
    exact .inr (.inl ⟨.inr (.inr rfl),h.imp_right fun eq => congrArg Subtype.val eq⟩)

theorem facets (f : WfIri) :
    Struct.DL.NormativeFacet iri f ↔ ∃ b, (family n text p).facetSpace iri f b := by
  rw [normative]
  constructor
  · rintro (h | rfl)
    · exact ⟨n 0,rfl,.inl ⟨h,0,rfl⟩⟩
    · obtain ⟨r,hr⟩ := p.inhabited
      exact ⟨text r,rfl,.inr ⟨rfl,r,hr,rfl⟩⟩
  · rintro ⟨_,_,⟨h,_⟩ | ⟨h,_⟩⟩
    · exact .inl h
    · exact .inr h

theorem arguments {n : Nat → A} {text : String → A} {p : Patterns} {u f : WfIri} {b : A}
    (h : (family n text p).facetSpace u f b) :
    (∃ k, n k = b) ∨ ∃ s, Strings.Text s ∧ text s = b := by
  rcases h.2 with ⟨_,k,hk⟩ | ⟨_,s,hs,eq⟩
  · exact .inl ⟨k,hk⟩
  · exact .inr ⟨s,p.text hs,eq⟩

private theorem pattern_not_length : ¬ Length Pattern.iri.val := by decide

/-- For faithful encodings, the extension at a length bound depends
only on the number of XML characters, independent of UTF-8 size. -/
theorem length_test {f : WfIri} (hf : Length f.val)
    (inj : ∀ j k, n j = n k → j = k) (k : Nat) (s : String) :
    (family n text p).facet f (n k) s ↔ LengthFacet.test f k s.length := by
  constructor
  · rintro (⟨j,eq,h⟩ | ⟨rfl,_⟩)
    · exact inj j k eq ▸ h
    · exact (pattern_not_length hf).elim
  · exact fun h => .inl ⟨k,rfl,h⟩

theorem pattern_test (inj : ∀ r t, p.legal r → p.legal t → text r = text t → r = t)
    {r : String} (hr : p.legal r) (s : String) :
    (family n text p).facet Pattern.iri (text r) s ↔ p.accepts r s := by
  constructor
  · rintro (⟨_,_,h⟩ | ⟨_,t,ht,eq,h⟩)
    · exact (pattern_not_length (LengthFacet.name h)).elim
    · exact inj t r ht hr eq ▸ h
  · exact fun h => .inr ⟨rfl,r,hr,rfl,h⟩

/-- In the combined map, even the same spelling cannot identify an
xsd:anyURI value with a member of xsd:string. -/
theorem disjoint (D : DatatypeMap A)
    (apart : ∀ u, D.names u → ¬ (family n text p).names u) (v : A ⊕ String)
    (h : ((family n text p).extend D apart).space iri v) :
    ¬ ((family n text p).extend D apart).space xsdString v := by
  obtain ⟨s,_,rfl⟩ := (DatatypeMap.Family.new_space (t := iri) apart rfl v).mp h
  intro same
  exact (by decide : xsdString ≠ iri)
    ((family n text p).space_name (dt := xsdString) (v := s) same)

/-- Relative text, spaces, and the empty string retain their spelling.
NUL is outside the XML 1.0 character repertoire. -/
theorem lexical_controls :
    (family n text p).lexical iri "../a#b" = some "../a#b" ∧
    (family n text p).lexical iri " a  b " = some " a  b " ∧
    (family n text p).lexical iri "" = some "" ∧
    (family n text p).lexical iri "\x00" = none := by
  refine ⟨identity n text p (by decide),identity n text p (by decide),
    identity n text p (by decide),?_⟩
  simp [family,show ¬ Strings.Text "\x00" by decide]

/-- A supplementary character occupies one XML character position. -/
theorem length_control (inj : ∀ j k, n j = n k → j = k) :
    (family n text p).facet ⟨xsd "length",rfl⟩ (n 1) "𐀀" :=
  (length_test n text p (.inl rfl) inj 1 _).mpr (.inl ⟨rfl,rfl⟩)

#print axioms value_iff
#print axioms lexical_iff
#print axioms identity
#print axioms image
#print axioms injective
#print axioms normative
#print axioms facets
#print axioms arguments
#print axioms length_test
#print axioms pattern_test
#print axioms disjoint
#print axioms lexical_controls
#print axioms length_control
end L4Factoidal.OWL.DS.AnyUri
