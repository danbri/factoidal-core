/-
OWL 2 Direct Semantics (Second Edition), Tables 3, 4 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Compare the size of a structural operand set with the size of its
image under the interpretation. A duplicate-free presentation of the
set can be chosen in any order, independently of the source document.
-/
import L4Factoidal.OWL.DirectAxioms
import L4Factoidal.OWL.EnumerationSize

namespace L4Factoidal.OWL.DS.Interpretation
open L4Factoidal.RDF Struct

private theorem image_distinct {α β : Type} (f : α → β) {xs ys : List α}
    (distinct : ys.Nodup) (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    (ys.map f).Nodup ↔ ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → f a ≠ f b := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  constructor
  · intro pairs a ha b hb
    exact List.Pairwise.forall_of_forall_of_flip (R := fun x y => x ≠ y → f x ≠ f y)
      (fun _ _ ne => (ne rfl).elim)
      (by apply List.Pairwise.imp _ pairs; exact fun h _ => h)
      (by apply List.Pairwise.imp _ pairs; exact fun h _ => Ne.symm h)
      ((same _).mp ha) ((same _).mp hb)
  · intro separate
    exact List.Pairwise.imp_of_mem (fun ha hb =>
      separate _ ((same _).mpr ha) _ ((same _).mpr hb)) distinct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
  (I : Interpretation v Obj Data)

/-- The class denoted by ObjectOneOf has one object per distinct
individual operand exactly when DifferentIndividuals holds.
This statement about satisfaction presupposes no unique-name rule. -/
theorem objectOneOf_size {xs ys : List Individual} (anns : List Annotation)
    (distinct : ys.Nodup) (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    (Direct.AtLeast ys.length (I.expr (.oneOf xs)) ∧
      ¬ Direct.AtLeast (ys.length+1) (I.expr (.oneOf xs))) ↔
      I.holds (.differentIndividuals anns xs) := by
  have entries : ∀ x, I.expr (.oneOf xs) x ↔ x ∈ ys.map I.individual := by
    intro x
    rw [expr,List.mem_map]
    simp only [same]
  have size := Direct.enumeration_size_iff entries
  rw [List.length_map] at size
  rw [size,holds]
  exact image_distinct I.individual distinct same

/-- DataOneOf compares literal values. This version uses the supplied
list of literal operands directly, so repeated terms also prevent the
bound from being attained. -/
theorem dataOneOf_size (xs : List WfLiteral) :
    (Direct.AtLeast xs.length (I.range (.oneOf xs)) ∧
      ¬ Direct.AtLeast (xs.length+1) (I.range (.oneOf xs))) ↔ (xs.map I.literal).Nodup := by
  have entries : ∀ x, I.range (.oneOf xs) x ↔ x ∈ xs.map I.literal := by
    intro x
    rw [range,List.mem_map]
  simpa only [List.length_map] using Direct.enumeration_size_iff entries

#print axioms objectOneOf_size
#print axioms dataOneOf_size
end L4Factoidal.OWL.DS.Interpretation
