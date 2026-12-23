/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4–5.6 and 5.8–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The restriction names take their linked meanings. The interpretations
of first, rest and nil still support all the class-list readings, and
the property extension at each resource is unchanged.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedListVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListRelations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedList
open L4Factoidal.RDF

variable {M : Family} (lit : WfLiteral → U M)
local notation "C" => ClassList.interp lit
local notation "J" => interp lit

private theorem seq {s : U M} {xs : List (U M)} (h : SeqIs J s xs) : SeqIs C s xs := by
  induction xs generalizing s with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨y,first,rest,tail⟩ := h
    exact ⟨y,first,rest,ih tail⟩

private theorem path (ps : List (U M)) (x y : U M) :
    PropertyPath J ps x y ↔ PropertyPath C ps x y := by
  induction ps generalizing x with
  | nil => exact Iff.rfl
  | cons p ps ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

private theorem transportBoolean (h : BooleanTables C) : BooleanTables J where
  intersectionOf z s cs read := h.intersectionOf z s cs (seq lit read)
  datatypeIntersection z s ds read := h.datatypeIntersection z s ds (seq lit read)
  unionOf z s cs read := h.unionOf z s cs (seq lit read)
  datatypeUnion z s ds read := h.datatypeUnion z s ds (seq lit read)
  complementOf := h.complementOf
  datatypeComplementOf := h.datatypeComplementOf
  oneOf z s xs read := h.oneOf z s xs (seq lit read)
  datatypeOneOf z s xs read := h.datatypeOneOf z s xs (seq lit read)

private theorem transportRelations (h : RelationTables C) : RelationTables J where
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

private theorem transportProperties (h : PropertyTables C) : PropertyTables J where
  chain q s ps read := by
    have same : PropertyPath J ps = PropertyPath C ps :=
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
  negativeValue := h.negativeValue
  negativeValueWitness := h.negativeValueWitness

/-- Boolean operations.
Says: every semantic sequence in this interpretation satisfies the
corresponding intersection, union and enumeration conditions.
Does not say: a sequence head has a unique reading. -/
theorem boolean : BooleanTables J := transportBoolean lit (ClassList.boolean lit)

/-- Relations.
Says: the class, property and individual relations still satisfy the
table conditions, including all list-based disjointness tests.
Does not say: distinct IRIs must denote distinct resources. -/
theorem relations : RelationTables J := transportRelations lit (ClassList.relations lit)

/-- Properties.
Says: the chain and key conditions transfer along with the other
property conditions in this interpretation.
Does not say: a property chain has only one possible path. -/
theorem properties : PropertyTables J := transportProperties lit (ClassList.properties lit)

/-- Restrictions.
Says: the linked restriction interpretation satisfies the mandatory
rows of Table 5.6 with these collection denotations.
Does not say: the optional tuple rows follow from the mandatory rows. -/
theorem restrictions (ns : NonnegativeValues J) : RestrictionTables J ns := by
  have h := Linked.restrictions lit ⟨ns.value,ns.distinct,ns.extension⟩
  refine ⟨h.someValues,h.allValues,h.hasValue,h.hasSelf,?_,?_,?_⟩
  · intro b
    have row := h.cardinality b
    cases b <;> exact row
  · intro b
    have row := h.onClass b
    cases b <;> exact row
  · intro b
    have row := h.onData b
    cases b <;> exact row

#print axioms boolean
#print axioms relations
#print axioms properties
#print axioms restrictions
end L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedList
