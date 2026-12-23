/-
OWL 2 Direct Semantics, Tables 7 and 10, §§2.4–2.5.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The ontology is the axiom closure after standardising apart. The
two editions use the same map and disambiguated structural inputs
here. A W3C reading presumes scope and agreement of the map with the
datatype meanings of the edition in question.
-/
import L4Factoidal.OWL.DirectGroupLaws

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D) {P : Ontology}

/-- A group of sources linked to the same data value through pairwise
disjoint properties satisfies DifferentIndividuals. The literals can
differ in spelling or datatype. All assertions share one assignment
of the anonymous individuals, including those in the conclusion. -/
theorem group_data_different {ps : List WfIri} {ann : List Annotation}
    {ys : List Individual} {w : V} (via : Individual → WfIri)
    (group : P (.disjointDataProperties ann ps))
    (included : ∀ y ∈ ys, via y ∈ ps)
    (distinct : ∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → via y ≠ via z)
    (links : ∀ y ∈ ys, ∃ anns l, P (.dataPropertyAssertion anns (via y) y l) ∧
      D.value l = some w) :
    let Q : Ontology := (· = .differentIndividuals [] ys)
    Entails v P Q ∧ FirstEdition.Entails v P Q := by
  dsimp only
  constructor <;> rintro o d I ⟨σ, sat⟩ <;> refine ⟨σ, ?_⟩ <;>
    rintro _ rfl y hy z hz ne
  all_goals
    obtain ⟨_, l, left, hl⟩ := links y hy
    obtain ⟨_, r, right, hr⟩ := links z hz
    let J := I.reassign σ
    have le : J.dp (via y) (J.individual y) (J.literal l) := sat _ left
    have rt : J.dp (via z) (J.individual z) (J.literal r) := sat _ right
    rw [J.literal_of_value hl] at le
    rw [J.literal_of_value hr] at rt
    exact J.disjoint_sources (ann := ann) (sat _ group) (included y hy)
      (included z hz) (distinct y hy z hz ne) le rt

#print axioms group_data_different
end L4Factoidal.OWL.DS
