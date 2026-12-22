/-
OWL 2 Direct Semantics (2012), Tables 5–7 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
OWL 2 Mapping to RDF Graphs (2012), Table 1.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

An enumeration supplies adjacent pairs. The conjunction of the pair
conditions is independent of the enumeration because it is equivalent
to the condition on all members. Every occurrence uses one fixed
assignment, including shared anonymous individuals.
-/
import L4Factoidal.OWL.DirectAxioms

namespace L4Factoidal.OWL.DS.Interpretation
open L4Factoidal.RDF Struct

section
variable {α β : Type} (f : α → β)

private def constantOn (xs : List α) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, f a = f b

private theorem constant_cons (a b : α) (xs : List α) :
    constantOn f (a :: b :: xs) ↔ f a = f b ∧ constantOn f (b :: xs) := by
  constructor
  · intro h
    exact ⟨h a (by simp) b (by simp),
      fun i hi j hj => h i (.tail _ hi) j (.tail _ hj)⟩
  · rintro ⟨eq, rest⟩
    have same (i : α) (hi : i ∈ a :: b :: xs) : f i = f b := by
      rcases List.mem_cons.mp hi with rfl | h
      · exact eq
      · exact rest i h b (by simp)
    exact fun i hi j hj => (same i hi).trans (same j hj).symm

private theorem constant_chain (xs : List α) :
    constantOn f xs ↔ ∀ pair ∈ xs.zip xs.tail, constantOn f [pair.1,pair.2] := by
  induction xs with
  | nil => simp [constantOn]
  | cons a xs ih =>
    cases xs with
    | nil => simp [constantOn]
    | cons b xs =>
      rw [constant_cons, ih]
      have two : constantOn f [a,b] ↔ f a = f b := by
        rw [constant_cons]
        simp [constantOn]
      simp only [List.tail_cons, List.zip_cons_cons, List.forall_mem_cons, two]

end

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)

private theorem class_extensions (ann : List Annotation) (cs : List ClassExpr) :
    I.holds (.equivalentClasses ann cs) ↔ constantOn I.expr cs := by
  constructor
  · intro h a ha b hb
    funext x
    exact propext (h a ha b hb x)
  · intro h a ha b hb x
    rw [h a ha b hb]

theorem equivalentClasses_iff_chain (ann : List Annotation) (cs : List ClassExpr) :
    I.holds (.equivalentClasses ann cs) ↔ ∀ pair ∈ cs.zip cs.tail,
      I.holds (.equivalentClasses ann [pair.1,pair.2]) := by
  simp only [I.class_extensions]
  exact constant_chain I.expr cs

theorem sameIndividual_iff_chain (ann : List Annotation) (is : List Individual) :
    I.holds (.sameIndividual ann is) ↔ ∀ pair ∈ is.zip is.tail,
      I.holds (.sameIndividual ann [pair.1,pair.2]) :=
  constant_chain I.individual is

private theorem binary_extensions {α β γ : Type} (f : α → β → γ → Prop) (ps : List α) :
    (∀ p ∈ ps, ∀ q ∈ ps, ∀ x y, f p x y ↔ f q x y) ↔ constantOn f ps := by
  constructor
  · intro h p hp q hq
    funext x y
    exact propext (h p hp q hq x y)
  · intro h p hp q hq x y
    rw [h p hp q hq]

theorem equivalentObjectProperties_iff_chain (ann : List Annotation) (ps : List ObjPropExpr) :
    I.holds (.equivalentObjectProperties ann ps) ↔ ∀ pair ∈ ps.zip ps.tail,
      I.holds (.equivalentObjectProperties ann [pair.1,pair.2]) := by
  simp only [holds, binary_extensions]
  exact constant_chain I.op ps

theorem equivalentDataProperties_iff_chain (ann : List Annotation) (ps : List WfIri) :
    I.holds (.equivalentDataProperties ann ps) ↔ ∀ pair ∈ ps.zip ps.tail,
      I.holds (.equivalentDataProperties ann [pair.1,pair.2]) := by
  simp only [holds, binary_extensions]
  exact constant_chain I.dp ps

#print axioms equivalentObjectProperties_iff_chain
#print axioms equivalentDataProperties_iff_chain
#print axioms equivalentClasses_iff_chain
#print axioms sameIndividual_iff_chain
end L4Factoidal.OWL.DS.Interpretation
