/-
OWL 2 Structural Specification §4.1 and Direct Semantics §§2.1–2.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A reference datatype map on exactly the real family, together with
its transport to larger universes. Numeric lexical forms denote exact
rationals in the common real domain. Additional real values, with no
literal spelling, are still available to interpretations.
-/
import L4Factoidal.OWL.NumericSpaces
import L4Factoidal.OWL.NumericLexical
import L4Factoidal.OWL.DirectExpressions

namespace L4Factoidal.OWL.DS.Numeric
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary RealValue

noncomputable def lexical (dt : WfIri) (s : String) : Option Rat :=
  if dt = rationalIRI then rational s
  else if dt = xsdDecimal then decimal s
  else (integer s).bind fun z => if inBounds dt z then some ↑z else none

theorem lexical_mem {dt : WfIri} {s : String} {q : Rat} (h : lexical dt s = some q) :
    space dt (ofRat q) := by
  unfold lexical at h
  split at h
  · next eq => exact .inr (.inl ⟨eq, q, rfl⟩)
  split at h
  · next eq => exact .inr (.inr (.inl ⟨eq, q, decimal_exact h, rfl⟩))
  obtain ⟨z, _, hz⟩ := Option.bind_eq_some_iff.mp h
  split at hz
  · next b =>
    cases hz
    exact .inr (.inr (.inr ⟨z, b, rfl⟩))
  · contradiction

theorem real_no_lexical (s : String) : lexical realIRI s = none := by
  unfold lexical
  rw [if_neg (by decide), if_neg (by decide)]
  cases integer s with
  | none => rfl
  | some z =>
    have n : ¬ inBounds realIRI z :=
      fun h => (by decide : ¬ integerType realIRI) (inBounds_type h)
    simp [n]

noncomputable def code (l : WfLiteral) : Option Rat :=
  if l.val.direction = none then lexical (literalTerm l).1 (literalTerm l).2 else none

theorem code_mem {l : WfLiteral} {q : Rat} (h : code l = some q) :
    space (literalTerm l).1 (ofRat q) := by
  unfold code at h
  split at h
  · exact lexical_mem h
  · contradiction

variable {V Obj Data : Type}

noncomputable def fragment (e : RealValue → V) : DatatypeMap V where
  names t := RealFamily t.val
  space t v := ∃ x, space t x ∧ e x = v
  lexical t s := (lexical t s).map fun q => e (ofRat q)
  facetSpace t f v := ∃ b, facetSpace t f b ∧ e b = v
  facet f v w := ∃ b x, facet f b x ∧ e b = v ∧ e x = w
  excludesLiteral := by decide
  space_name := by
    rintro t v ⟨x, h, _⟩
    exact space_name h
  lexical_mem := by
    intro t s v h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, lexical_mem hq, rfl⟩
  facet_name := by
    rintro t f v ⟨b, h, _⟩
    exact h.1

noncomputable def numericMap : DatatypeMap RealValue := fragment id

/-- This is a hypothesis on a map for questions using all real-family
datatypes. Mere agreement on an empty overlap cannot satisfy it. -/
structure Agrees (D : DatatypeMap V) (e : RealValue → V) : Prop where
  injective : ∀ {x y}, e x = e y → x = y
  name : ∀ {dt : WfIri}, RealFamily dt.val → D.names dt
  agreement : D.AgreesWith (fragment e)

theorem agrees : Agrees numericMap id :=
  ⟨fun eq => eq, fun h => h, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩⟩

namespace Agrees
variable {D : DatatypeMap V} {e : RealValue → V} (laws : Agrees D e)
variable {v : Vocabulary D} (I : Interpretation v Obj Data)
include laws

theorem space_iff {dt : WfIri} (t : RealFamily dt.val) (a : V) :
    D.space dt a ↔ ∃ x, space dt x ∧ e x = a := by
  rw [(laws.agreement _ (laws.name t) t).1]
  exact Iff.rfl

theorem mem {dt : WfIri} {x : RealValue} (h : space dt x) : D.space dt (e x) :=
  (laws.space_iff (space_name h) _).mpr ⟨x, h, rfl⟩

theorem value {l : WfLiteral} {q : Rat} (h : code l = some q) :
    D.value l = some (e (ofRat q)) := by
  have t := space_name (code_mem h)
  unfold code at h
  unfold DatatypeMap.value
  split at h
  · next dir =>
    rw [if_pos dir, (laws.agreement _ (laws.name t) t).2.1]
    simp only [fragment, h, Option.map_some]
  · contradiction

theorem literal {l : WfLiteral} {q : Rat} (h : code l = some q) :
    I.literal l = I.embed (e (ofRat q)) := I.literal_of_value (laws.value h)

theorem same_value {a b : WfLiteral} {p q : Rat}
    (ha : code a = some p) (hb : code b = some q) :
    I.literal a = I.literal b ↔ p = q := by
  rw [laws.literal I ha, laws.literal I hb]
  exact ⟨fun eq => ofRat_eq.mp (laws.injective (I.injective
    (laws.mem (code_mem ha)) (laws.mem (code_mem hb)) eq)), fun eq => by rw [eq]⟩

theorem datatype_iff {dt : WfIri} (t : RealFamily dt.val) (x : RealValue) :
    I.datatype dt (I.embed (e x)) ↔ space dt x := by
  rw [I.agrees _ (laws.name t)]
  constructor
  · rintro ⟨a, ha, he⟩
    obtain rfl := I.injective ha (laws.mem (space_real x)) he
    obtain ⟨y, hy, eq⟩ := (laws.space_iff t _).mp ha
    rwa [← laws.injective eq]
  · exact fun h => ⟨_, laws.mem h, rfl⟩

end Agrees

#print axioms real_no_lexical
#print axioms agrees
#print axioms Agrees.same_value
#print axioms Agrees.datatype_iff

end L4Factoidal.OWL.DS.Numeric
