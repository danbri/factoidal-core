/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4–5.5 and 5.8–5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The minimum witness keeps the RDF collections of the class-list
model. Its property extensions change, so the disjointness test
on each pair of positions needs a separate argument.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListRelations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
open L4Factoidal.RDF RL

variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp n lit

/-- The two interpretations agree on first, rest and nil. Any
reading in the minimum model is a reading in the class-list model. -/
theorem classRead {s : U M} {xs : List (U M)} (read : SeqIs J s xs) : SeqIs I s xs := by
  induction xs generalizing s with
  | nil => exact read
  | cons x xs ih =>
    obtain ⟨t,first,rest,tail⟩ := read
    exact ⟨t,first,rest,ih tail⟩

theorem boolean : BooleanTables J where
  intersectionOf z s cs read := (ClassList.boolean lit).intersectionOf z s cs (classRead n lit read)
  datatypeIntersection z s ds read :=
    (ClassList.boolean lit).datatypeIntersection z s ds (classRead n lit read)
  unionOf z s cs read := (ClassList.boolean lit).unionOf z s cs (classRead n lit read)
  datatypeUnion z s ds read := (ClassList.boolean lit).datatypeUnion z s ds (classRead n lit read)
  complementOf := (ClassList.boolean lit).complementOf
  datatypeComplementOf := (ClassList.boolean lit).datatypeComplementOf
  oneOf z s xs read := (ClassList.boolean lit).oneOf z s xs (classRead n lit read)
  datatypeOneOf z s xs read := (ClassList.boolean lit).datatypeOneOf z s xs (classRead n lit read)

/-- Table 5.9 allows us to test each pair using the unchanged
owl:propertyDisjointWith relation, even when the two positions
denote the same property. -/
private theorem disjoint (ps : List (U M)) :
    RelationTables.DisjointProperties I ps ↔ RelationTables.DisjointProperties J ps := by
  have old := (ClassList.relations lit).propertyDisjointWith
  have new := (MaximumRole.relations n lit).propertyDisjointWith
  constructor
  · rintro ⟨typed,h⟩
    exact ⟨typed,fun j k ne => ((new _ _).mp ((old _ _).mpr
      ⟨typed _ (List.get_mem ps j),typed _ (List.get_mem ps k),h j k ne⟩)).2.2⟩
  · rintro ⟨typed,h⟩
    exact ⟨typed,fun j k ne => ((old _ _).mp ((new _ _).mpr
      ⟨typed _ (List.get_mem ps j),typed _ (List.get_mem ps k),h j k ne⟩)).2.2⟩

theorem relations : RelationTables J where
  subClassOf := (MaximumRole.relations n lit).subClassOf
  subPropertyOf := (MaximumRole.relations n lit).subPropertyOf
  domain := (MaximumRole.relations n lit).domain
  range := (MaximumRole.relations n lit).range
  sameAs := (MaximumRole.relations n lit).sameAs
  differentFrom := (MaximumRole.relations n lit).differentFrom
  equivalentClass := (MaximumRole.relations n lit).equivalentClass
  disjointWith := (MaximumRole.relations n lit).disjointWith
  equivalentProperty := (MaximumRole.relations n lit).equivalentProperty
  propertyDisjointWith := (MaximumRole.relations n lit).propertyDisjointWith
  disjointUnionOf z s cs read := (ClassList.relations lit).disjointUnionOf z s cs
    (classRead n lit read)
  allDifferent s xs read := (ClassList.relations lit).allDifferent s xs (classRead n lit read)
  distinctMembers s xs read := (ClassList.relations lit).distinctMembers s xs (classRead n lit read)
  allDisjointClasses s xs read := (ClassList.relations lit).allDisjointClasses s xs
    (classRead n lit read)
  allDisjointProperties s ps read := ((ClassList.relations lit).allDisjointProperties s ps
    (classRead n lit read)).trans (disjoint n lit ps)

#print axioms classRead
#print axioms boolean
#print axioms relations
end L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
