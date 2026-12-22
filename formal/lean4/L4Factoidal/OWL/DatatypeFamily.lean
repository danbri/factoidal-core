/-
Combining OWL 2 datatype meanings, Structural Specification §4,
Direct Semantics §2.1, RDF-Based Semantics Definition 4.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps

The values of a new family may be disjoint from the existing map
even though all its facet arguments come from that map. For instance
a length bound on binary data is a nonnegative integer.
-/
import L4Factoidal.OWL.DatatypeSum
import L4Factoidal.OWL.DatatypeVocabulary

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

namespace LengthFacet

def test (f : WfIri) (bound actual : Nat) : Prop :=
  (f.val = xsd "length" ∧ actual = bound) ∨
  (f.val = xsd "minLength" ∧ bound ≤ actual) ∨
  (f.val = xsd "maxLength" ∧ actual ≤ bound)

theorem name {f : WfIri} {b n : Nat} (h : test f b n) : Length f.val :=
  h.imp And.left (fun t => t.imp And.left And.left)

theorem exact (f : WfIri) (n : Nat) : test f n n ↔ Length f.val := by
  simp [test,Length]

end LengthFacet

namespace DatatypeMap

structure Family (A B : Type) where
  names : WfIri → Prop
  space : WfIri → B → Prop
  lexical : WfIri → String → Option B
  facetSpace : WfIri → WfIri → A → Prop
  facet : WfIri → A → B → Prop
  excludesLiteral : ¬ names rdfsLiteral
  space_name : ∀ {dt v}, space dt v → names dt
  lexical_mem : ∀ {dt s v}, lexical dt s = some v → space dt v
  facet_name : ∀ {dt f v}, facetSpace dt f v → names dt

namespace Family
variable {A B : Type} (F : Family A B) (D : DatatypeMap A)
    (apart : ∀ t, D.names t → ¬ F.names t)

/-- A new name and a new target value select the new facet tests.
An existing datatype keeps the exact same admissible arguments. -/
def extend (apart : ∀ t, D.names t → ¬ F.names t) : DatatypeMap (A ⊕ B) where
  names t := D.names t ∨ F.names t
  space t := Sum.elim (D.space t) (F.space t)
  lexical t s := (D.lexical t s).map Sum.inl <|> (F.lexical t s).map Sum.inr
  facetSpace t f := Sum.elim (fun x => D.facetSpace t f x ∨ F.facetSpace t f x) (fun _ => False)
  facet f := Sum.elim (fun b => Sum.elim (D.facet f b) (F.facet f b)) (fun _ _ => False)
  excludesLiteral h := h.elim D.excludesLiteral F.excludesLiteral
  space_name {dt v} := by
    cases v
    · exact fun h => .inl (D.space_name h)
    · exact fun h => .inr (F.space_name h)
  lexical_mem := by
    intro t s v h
    cases hl : D.lexical t s <;> cases hr : F.lexical t s <;> simp [hl,hr] at h
    · subst v
      exact F.lexical_mem hr
    · subst v
      exact D.lexical_mem hl
    · exact False.elim (apart _ (D.space_name (D.lexical_mem hl)) (F.space_name (F.lexical_mem hr)))
  facet_name {dt f v} := by
    cases v
    · exact fun h => Or.imp D.facet_name F.facet_name h
    · exact False.elim

theorem embedding : Embedding D (F.extend D apart) Sum.inl where
  injective := Sum.inl.inj
  name h := .inl h
  space {t} ht x := by
    cases x <;> simp [extend]
    exact fun h => apart _ ht (F.space_name h)
  lexical {t} ht s := by
    have none : F.lexical t s = Option.none := by
      cases eq : F.lexical t s with
      | none => rfl
      | some v => exact (apart _ ht (F.space_name (F.lexical_mem eq))).elim
    simp [extend,none]
  facetSpace {t} ht f x := by
    cases x <;> simp [extend]
    exact fun h => (apart _ ht (F.facet_name h)).elim
  facet _ _ _ := Iff.rfl

variable {F D apart} {t : WfIri}

theorem new_space (apart : ∀ t, D.names t → ¬ F.names t) (ht : F.names t) (v : A ⊕ B) :
    (F.extend D apart).space t v ↔ ∃ x, F.space t x ∧ Sum.inr x = v := by
  cases v <;> simp [extend]
  exact fun h => apart _ (D.space_name h) ht

theorem new_lexical (apart : ∀ t, D.names t → ¬ F.names t) (ht : F.names t) (s : String) :
    (F.extend D apart).lexical t s = (F.lexical t s).map Sum.inr := by
  have none : D.lexical t s = Option.none := by
    cases eq : D.lexical t s with
    | none => rfl
    | some v => exact (apart _ (D.space_name (D.lexical_mem eq)) ht).elim
  simp [extend,none]

theorem arguments (apart : ∀ t, D.names t → ¬ F.names t) (ht : F.names t)
    (f : WfIri) (b : A ⊕ B) :
    (F.extend D apart).facetSpace t f b ↔ ∃ a, F.facetSpace t f a ∧ Sum.inl a = b := by
  cases b <;> simp [extend]
  exact fun h => (apart _ (D.facet_name h) ht).elim

/-- A facet with an argument from the original value domain cuts
only the value space of the datatype being restricted. -/
theorem cut (apart : ∀ t, D.names t → ¬ F.names t) (ht : F.names t)
    (f : WfIri) (b : A) (y : A ⊕ B) :
    (F.extend D apart).facetExtension t f (.inl b) y ↔
      ∃ x, F.space t x ∧ F.facet f b x ∧ Sum.inr x = y := by
  rw [facetExtension,new_space apart ht]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,hx,h,rfl⟩
  · rintro ⟨x,hx,h,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,h⟩

#print axioms embedding
#print axioms new_space
#print axioms new_lexical
#print axioms arguments
#print axioms cut
end Family
end DatatypeMap
end L4Factoidal.OWL.DS
