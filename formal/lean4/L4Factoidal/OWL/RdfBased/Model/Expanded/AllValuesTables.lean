/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4–5.5 and 5.8–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

When every resource is a literal value, the typing of classes
suffices for the datatype conclusions. The two negative assertion
relations coincide. Property extensions and lists are unchanged.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListRelations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
open L4Factoidal.RDF RL

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp lit

private theorem seq {s : U M} {xs : List (U M)} (h : SeqIs J s xs) : SeqIs I s xs := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨l,first,rest,tail⟩ := h
    exact ⟨l,first,rest,ih tail⟩

private theorem path (ps : List (U M)) (x y : U M) :
    PropertyPath J ps x y ↔ PropertyPath I ps x y := by
  induction ps generalizing x with
  | nil => exact Iff.rfl
  | cons p ps ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

theorem boolean : BooleanTables J := by
  have h := ClassList.boolean lit
  exact {
    intersectionOf z s cs read := h.intersectionOf z s cs (seq lit read)
    datatypeIntersection z s ds read _ _ edge :=
      ((h.intersectionOf z s ds (seq lit read)).mp edge).1
    unionOf z s cs read := h.unionOf z s cs (seq lit read)
    datatypeUnion z s ds read _ _ edge :=
      ((h.unionOf z s ds (seq lit read)).mp edge).1
    complementOf := h.complementOf
    datatypeComplementOf z d edge := (no_link lit z d edge).elim
    oneOf z s xs read := h.oneOf z s xs (seq lit read)
    datatypeOneOf z s xs read _ _ edge :=
      ((h.oneOf z s xs (seq lit read)).mp edge).1
  }

theorem relations : RelationTables J := by
  have h := ClassList.relations lit
  exact {
    subClassOf := h.subClassOf
    subPropertyOf := h.subPropertyOf
    domain := h.domain
    range := h.range
    sameAs := h.sameAs
    differentFrom := h.differentFrom
    equivalentClass := h.equivalentClass
    disjointWith := h.disjointWith
    equivalentProperty := h.equivalentProperty
    propertyDisjointWith := h.propertyDisjointWith
    disjointUnionOf z s cs read := h.disjointUnionOf z s cs (seq lit read)
    allDifferent s xs read := h.allDifferent s xs (seq lit read)
    distinctMembers s xs read := h.distinctMembers s xs (seq lit read)
    allDisjointClasses s xs read := h.allDisjointClasses s xs (seq lit read)
    allDisjointProperties s xs read := h.allDisjointProperties s xs (seq lit read)
  }

/-- The original negative individual witnesses also have the
target-value edge. The assertion-property edge gives membership
in the data property class for every such witness. -/
theorem properties : PropertyTables J := by
  have h := ClassList.properties lit
  have assertion := (ClassList.vocabulary lit false).properties.assertionProperty
  exact {
    chain q s ps read := by
      have same : PropertyPath J ps = PropertyPath I ps :=
        funext fun x => funext fun y => propext (path lit ps x y)
      rw [same]
      exact h.chain q s ps (seq lit read)
    inverse := h.inverse
    functional := h.functional
    inverseFunctional := h.inverseFunctional
    reflexive := h.reflexive
    irreflexive := h.irreflexive
    symmetric := h.symmetric
    asymmetric := h.asymmetric
    transitive := h.transitive
    hasKey c s ps read := h.hasKey c s ps (seq lit read)
    negativeIndividual := h.negativeIndividual
    negativeIndividualWitness := h.negativeIndividualWitness
    negativeValue z a p v hit :=
      ⟨(assertion.2 z p hit.2.1).2,h.negativeIndividual z a p v hit⟩
    negativeValueWitness a p v hp _ missing :=
      h.negativeIndividualWitness a p v hp missing
  }

#print axioms boolean
#print axioms relations
#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
