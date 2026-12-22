/-
OWL 2 Structural Specification §4.5 and XSD 1.1 §§3.3.15–16, 4.3.1–3.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Binary_Data
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/

Each value space is a separate copy of the finite octet sequences.
The three length facets take their arguments from a shared numeric
space. Lexical forms are raw RDF strings, with no XML Schema validator
or implementation-specific decoding step.
-/
import L4Factoidal.OWL.DatatypeFamily
import L4Factoidal.OWL.HexSemantics
import L4Factoidal.OWL.Base64Semantics

namespace L4Factoidal.OWL.DS.Binary
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

inductive Format where
  | hex | base64
  deriving DecidableEq

def Format.iri : Format → WfIri
  | .hex => ⟨"http://www.w3.org/2001/XMLSchema#hexBinary",rfl⟩
  | .base64 => ⟨"http://www.w3.org/2001/XMLSchema#base64Binary",rfl⟩

theorem iri_injective {j k : Format} (h : j.iri = k.iri) : j = k := by
  cases j <;> cases k <;> first | rfl | contradiction

abbrev Octets := List (Fin 256)
abbrev Value := Format × Octets

def Lex : Format → String → Octets → Prop
  | .hex => Hex
  | .base64 => Base64

theorem unique {k : Format} {s : String} {a b : Octets}
    (ha : Lex k s a) (hb : Lex k s b) : a = b := by
  cases k
  · exact hex_unique ha hb
  · exact base64_unique ha hb

theorem onto (k : Format) (a : Octets) : ∃ s, Lex k s a := by
  cases k
  · exact hex_onto a
  · exact base64_onto a

private def Denotes (t : WfIri) (s : String) (x : Value) : Prop :=
  t = x.1.iri ∧ Lex x.1 s x.2

noncomputable def lexical (t : WfIri) (s : String) : Option Value := by
  classical
  exact if h : ∃ x, Denotes t s x then some h.choose else none

theorem lexical_iff {t : WfIri} {s : String} {x : Value} :
    lexical t s = some x ↔ t = x.1.iri ∧ Lex x.1 s x.2 := by
  unfold lexical
  split
  · rename_i h
    obtain ⟨name,lex⟩ := h.choose_spec
    refine ⟨fun eq => Option.some.inj eq ▸ h.choose_spec,?_⟩
    rintro ⟨eq,ok⟩
    have same := iri_injective (name.symm.trans eq)
    rw [same] at lex
    exact congrArg some (Prod.ext same (unique lex ok))
  · rename_i h
    exact iff_of_false (by simp) (fun ok => h ⟨_,ok⟩)

variable {A B : Type}

noncomputable def family (n : Nat → A) : DatatypeMap.Family A Value where
  names t := ∃ k : Format, t = k.iri
  space t v := t = v.1.iri
  lexical := lexical
  facetSpace t f b := (∃ k : Format, t = k.iri) ∧ Length f.val ∧ ∃ m, n m = b
  facet f b x := ∃ m, n m = b ∧ LengthFacet.test f m x.2.length
  excludesLiteral := by rintro ⟨k,h⟩; cases k <;> contradiction
  space_name h := ⟨_,h⟩
  lexical_mem h := (lexical_iff.mp h).1
  facet_name h := h.1

theorem facets (n : Nat → A) (k : Format) (f : WfIri) :
    Struct.DL.NormativeFacet k.iri f ↔ ∃ b, (family n).facetSpace k.iri f b := by
  have iff : Struct.DL.NormativeFacet k.iri f ↔ Length f.val := by
    cases k <;> simp +decide [Struct.DL.NormativeFacet]
  rw [iff]
  exact ⟨fun h => ⟨n 0,⟨k,rfl⟩,h,0,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

/-- A map can include additional names and values. The length arguments
are supplied by an embedding of the natural numbers in its domain. -/
structure Laws (D : DatatypeMap A) (n : Nat → A) (e : Value → A) : Prop where
  injective : ∀ {x y}, e x = e y → x = y
  name : ∀ k : Format, D.names k.iri
  space : ∀ (k : Format) x, D.space k.iri x ↔ ∃ a, e (k,a) = x
  lexical : ∀ (k : Format) s x, D.lexical k.iri s = some x ↔ ∃ a, Lex k s a ∧ e (k,a) = x
  arguments : ∀ (k : Format) f b, D.facetSpace k.iri f b ↔ Length f.val ∧ ∃ m, n m = b
  test : ∀ (k : Format) a f m, Length f.val →
    (D.facet f (n m) (e (k,a)) ↔ LengthFacet.test f m a.length)

variable {D : DatatypeMap A} {n : Nat → A} {e : Value → A}

theorem laws (apart : ∀ t, D.names t → ¬ (family n).names t)
    (inj : ∀ a b, n a = n b → a = b) :
    Laws ((family n).extend D apart) (Sum.inl ∘ n) Sum.inr where
  injective := Sum.inr.inj
  name k := .inr ⟨k,rfl⟩
  space k x := by
    rw [DatatypeMap.Family.new_space apart ⟨k,rfl⟩]
    constructor
    · rintro ⟨⟨j,a⟩,same,rfl⟩
      obtain rfl : k = j := iri_injective same
      exact ⟨_,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(k,a),rfl,rfl⟩
  lexical k s x := by
    rw [DatatypeMap.Family.new_lexical apart ⟨k,rfl⟩,Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨j,a⟩,read,rfl⟩
      obtain ⟨same,ok⟩ := lexical_iff.mp read
      obtain rfl : k = j := iri_injective same
      exact ⟨a,ok,rfl⟩
    · rintro ⟨a,ok,rfl⟩
      exact ⟨(k,a),lexical_iff.mpr ⟨rfl,ok⟩,rfl⟩
  arguments k f b := by
    rw [DatatypeMap.Family.arguments apart ⟨k,rfl⟩]
    constructor
    · rintro ⟨_,⟨_,len,m,rfl⟩,rfl⟩
      exact ⟨len,m,rfl⟩
    · rintro ⟨len,m,rfl⟩
      exact ⟨_,⟨⟨k,rfl⟩,len,m,rfl⟩,rfl⟩
  test k a f m _ := by
    constructor
    · rintro ⟨p,eq,h⟩
      exact inj p m eq ▸ h
    · exact fun h => ⟨m,rfl,h⟩

namespace Laws
variable (h : Laws D n e)
include h

theorem disjoint (v : A) (hex : D.space Format.hex.iri v) (b64 : D.space Format.base64.iri v) :
    False := by
  obtain ⟨a,rfl⟩ := (h.space _ _).mp hex
  obtain ⟨b,eq⟩ := (h.space _ _).mp b64
  exact nomatch h.injective eq

theorem extension (k : Format) (m : Nat) {f : WfIri} (len : Length f.val) (x : A) :
    D.facetExtension k.iri f (n m) x ↔ ∃ a : Octets, LengthFacet.test f m a.length ∧ e (k,a) = x := by
  rw [DatatypeMap.facetExtension,h.space]
  constructor
  · rintro ⟨⟨a,rfl⟩,ok⟩
    exact ⟨a,(h.test k a f m len).mp ok,rfl⟩
  · rintro ⟨a,ok,rfl⟩
    exact ⟨⟨a,rfl⟩,(h.test k a f m len).mpr ok⟩

theorem lift {E : DatatypeMap B} {i : A → B} (emb : D.Embedding E i) :
    Laws E (i ∘ n) (i ∘ e) where
  injective eq := h.injective (emb.injective eq)
  name k := emb.name (h.name k)
  space k v := by
    rw [emb.space (h.name k)]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,rfl⟩ := (h.space k _).mp hx
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,(h.space _ _).mpr ⟨a,rfl⟩,rfl⟩
  lexical k s v := by
    rw [emb.lexical (h.name k),Option.map_eq_some_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (h.lexical k s _).mp hx
      exact ⟨a,ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨_,(h.lexical k s _).mpr ⟨a,ha,rfl⟩,rfl⟩
  arguments k f v := by
    rw [emb.facetSpace (h.name k)]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨len,m,rfl⟩ := (h.arguments k f _).mp hx
      exact ⟨len,m,rfl⟩
    · rintro ⟨len,m,rfl⟩
      exact ⟨_,(h.arguments k f _).mpr ⟨len,m,rfl⟩,rfl⟩
  test k a f m len := (emb.facet ..).trans (h.test k a f m len)

#print axioms disjoint
#print axioms extension
#print axioms lift
end Laws
#print axioms lexical_iff
#print axioms facets
#print axioms laws
end L4Factoidal.OWL.DS.Binary
