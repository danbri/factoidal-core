/-
OWL 2 RDF-Based Semantics (2012), §5, Tables 5.4–5.6 and 5.8–5.15.
In this interpretation the first and rest extensions are inhabited
but no rest edge reaches rdf:nil. Sequence conditions apply only to
the empty reading. The same vocabulary rows for expressions, classes
and properties are inherited from the collection interpretation.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListRelations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList
open L4Factoidal.RDF RL

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp lit

/-- In particular, a first edge at rdf:nil need not remove its
empty reading or provide a nonempty reading. -/
theorem first_at_nil : (J).iext ((J).iIri rdfFirst) ((J).iIri rdfNil) ((J).iIri owlThing) :=
  ClassList.universal lit nil

/-- Each rest object is a type. The projected type relation has
no edge to the resource representing rdf:nil. -/
theorem no_rest_nil (s : U M) : ¬ (J).iext ((J).iIri rdfRest) s nil := by
  have noType : ∀ p : Point, ¬ Rel (lo 0) p 45 := by
    unfold Rel
    decide +kernel
  exact fun h => noType (tag s) ((icext_iff lit s nil).mp h)

theorem only_nil {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    s = nil ∧ xs = [] := by
  induction xs generalizing s with
  | nil => exact ⟨read,rfl⟩
  | cons x xs ih =>
    obtain ⟨t,_,edge,tail⟩ := read
    obtain ⟨rfl,_⟩ := ih tail
    exact (no_rest_nil lit s edge).elim

private theorem sequence {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    SeqIs I s xs := by
  obtain ⟨rfl,rfl⟩ := only_nil lit read
  exact rfl

/-! If the new list predicates introduce no new sequence readings,
the original conditions still hold. Arbitrary property paths are
unchanged as they inspect the relation on domain elements. -/
section Transport

/-- Specializing the following abstract replacement to the original
collection model must agree definitionally with OpenList.interp.
The guard checks both IRI equalities after screening by length. -/
private abbrev replaceListPredicates (i : RDF.Interp) (target : i.idom) : RDF.Interp :=
  { i with iIri := fun u =>
    let localByte := u.val.toByteArray.data.toList[43]?
    if (u.val.utf8ByteSize == 48 && localByte == some 102 && u == rdfFirst) ||
       (u.val.utf8ByteSize == 47 && localByte == some 114 && u == rdfRest) then target
    else i.iIri u }

variable {i : RDF.Interp} (target : i.idom)
local notation "K" => replaceListPredicates i target

private theorem path (ps : List i.idom) (x y : i.idom) :
    PropertyPath K ps x y ↔ PropertyPath i ps x y := by
  induction ps generalizing x with
  | nil => exact Iff.rfl
  | cons p ps ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

private theorem transportBoolean
    (lift : ∀ {s : i.idom} {xs : List i.idom}, SeqIs K s xs → SeqIs i s xs)
    (h : BooleanTables i) : BooleanTables K where
  intersectionOf z s cs read := h.intersectionOf z s cs (lift read)
  datatypeIntersection z s ds read := h.datatypeIntersection z s ds (lift read)
  unionOf z s cs read := h.unionOf z s cs (lift read)
  datatypeUnion z s ds read := h.datatypeUnion z s ds (lift read)
  complementOf := h.complementOf
  datatypeComplementOf := h.datatypeComplementOf
  oneOf z s xs read := h.oneOf z s xs (lift read)
  datatypeOneOf z s xs read := h.datatypeOneOf z s xs (lift read)

private theorem transportRelations
    (lift : ∀ {s : i.idom} {xs : List i.idom}, SeqIs K s xs → SeqIs i s xs)
    (h : RelationTables i) : RelationTables K where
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
  disjointUnionOf z s cs read := h.disjointUnionOf z s cs (lift read)
  allDifferent s xs read := h.allDifferent s xs (lift read)
  distinctMembers s xs read := h.distinctMembers s xs (lift read)
  allDisjointClasses s xs read := h.allDisjointClasses s xs (lift read)
  allDisjointProperties s xs read := h.allDisjointProperties s xs (lift read)

private theorem transportProperties
    (lift : ∀ {s : i.idom} {xs : List i.idom}, SeqIs K s xs → SeqIs i s xs)
    (h : PropertyTables i) : PropertyTables K where
  chain q s ps read := by
    have same : PropertyPath K ps = PropertyPath i ps :=
      funext fun x => funext fun y => propext (path target ps x y)
    rw [same]
    exact h.chain q s ps (lift read)
  inverse := h.inverse
  functional := h.functional
  inverseFunctional := h.inverseFunctional
  reflexive := h.reflexive
  irreflexive := h.irreflexive
  symmetric := h.symmetric
  asymmetric := h.asymmetric
  transitive := h.transitive
  hasKey c s ps read := h.hasKey c s ps (lift read)
  negativeIndividual := h.negativeIndividual
  negativeIndividualWitness := h.negativeIndividualWitness
  negativeValue := h.negativeValue
  negativeValueWitness := h.negativeValueWitness

end Transport

theorem boolean : BooleanTables J :=
  transportBoolean (i := I) (prop 0) (sequence lit) (ClassList.boolean lit)

theorem relations : RelationTables J :=
  transportRelations (i := I) (prop 0) (sequence lit) (ClassList.relations lit)

theorem propertyTables : PropertyTables J :=
  transportProperties (i := I) (prop 0) (sequence lit) (ClassList.properties lit)

#print axioms first_at_nil
#print axioms no_rest_nil
#print axioms only_nil
#print axioms boolean
#print axioms relations
#print axioms propertyTables
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList
