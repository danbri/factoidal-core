/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4–5.6 and 5.8–5.15.
Only owl:Ontology has a new denotation. The same
sequence readings, paths and class extensions witness the other rows.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.NoOntology
import L4Factoidal.OWL.RdfBased.Model.Expanded.Relations
import L4Factoidal.OWL.RdfBased.Model.Expanded.Properties

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.NoOntology
open L4Factoidal.RDF

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

/-- Model construction.
Says: the restriction rows hold with an empty owl:onProperty extension.
Does not say: all interpretations have empty restriction relations. -/
theorem restrictions (ns : NonnegativeValues J) : RestrictionTables J ns where
  someValues _ _ _ _ e := (no_link lit _ _ e).elim
  allValues _ _ _ _ e := (no_link lit _ _ e).elim
  hasValue _ _ _ _ e := (no_link lit _ _ e).elim
  hasSelf _ _ _ _ e := (no_link lit _ _ e).elim
  cardinality _ _ _ _ _ e := (no_link lit _ _ e).elim
  onClass _ _ _ _ _ _ e := (no_link lit _ _ e).elim
  onData _ _ _ _ _ _ e := (no_link lit _ _ e).elim

/-- Model construction.
Says: this interpretation has no rdf:first edges.
Does not say: arbitrary RDF collections are empty. -/
theorem empty : EmptySequences.Empty J := no_first lit
/-- Model construction.
Says: no datatype restriction uses the empty list here.
Does not say: all OWL lists are nonempty. -/
theorem atNil : EmptySequences.EmptyRestriction J := Expanded.atNil lit

/-- Model construction.
Says: each sequence reading is preserved by restoring the original assignment.
Does not say: RDF syntax restricts lists to a single reading. -/
private theorem seq {s : U M} {xs : List (U M)} (h : SeqIs J s xs) : SeqIs I s xs := by
  obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty lit) h
  exact rfl

/-- Model construction.
Says: property paths between given resources are unchanged.
Does not say: an arbitrary IRI reassignment preserves named paths. -/
private theorem path (ps : List (U M)) (x y : U M) :
    PropertyPath J ps x y ↔ PropertyPath I ps x y := by
  induction ps generalizing x with
  | nil => exact Iff.rfl
  | cons p ps ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

/-- Model construction.
Says: Boolean conditions transfer through the unchanged sequence readings.
Does not say: the models agree on every class name. -/
private theorem transportBoolean (h : BooleanTables I) : BooleanTables J where
  intersectionOf z s cs read := h.intersectionOf z s cs (seq lit read)
  datatypeIntersection z s ds read := h.datatypeIntersection z s ds (seq lit read)
  unionOf z s cs read := h.unionOf z s cs (seq lit read)
  datatypeUnion z s ds read := h.datatypeUnion z s ds (seq lit read)
  complementOf := h.complementOf
  datatypeComplementOf := h.datatypeComplementOf
  oneOf z s xs read := h.oneOf z s xs (seq lit read)
  datatypeOneOf z s xs read := h.datatypeOneOf z s xs (seq lit read)

/-- Model construction.
Says: the relation conditions are preserved under this change.
Does not say: the models agree on all ground triples. -/
private theorem transportRelations (h : RelationTables I) : RelationTables J where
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

/-- Model construction.
Says: the property conditions are preserved under this change.
Does not say: similar changes of arbitrary vocabulary preserve these conditions. -/
private theorem transportProperties (h : PropertyTables I) : PropertyTables J where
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
  negativeValue := h.negativeValue
  negativeValueWitness := h.negativeValueWitness

/-- Model construction.
Says: the model satisfies the Boolean class expression conditions.
Does not say: the model represents every expression syntactically. -/
theorem boolean : BooleanTables J := transportBoolean lit (Expanded.boolean lit)
/-- Model construction.
Says: the model satisfies the class and property relation conditions.
Does not say: all valid relations are explicit in an input graph. -/
theorem relations : RelationTables J := transportRelations lit (Expanded.relations lit)
/-- Model construction.
Says: the model satisfies the property characteristic and assertion conditions.
Does not say: all named properties have identical extensions. -/
theorem properties : PropertyTables J := transportProperties lit (property_tables lit)

#print axioms restrictions
#print axioms empty
#print axioms atNil
#print axioms seq
#print axioms path
#print axioms transportBoolean
#print axioms transportRelations
#print axioms transportProperties
#print axioms boolean
#print axioms relations
#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.NoOntology
