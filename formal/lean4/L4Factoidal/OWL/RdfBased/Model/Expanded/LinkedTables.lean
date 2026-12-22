/-
OWL 2 RDF-Based Semantics Tables 5.4–5.6 and 5.8–5.15 in the
interpretation with an inhabited owl:onProperty. No assumption of
comprehension is used. Sequence and path conditions carry across
because their defining names and the extension function are fixed.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.Relations
import L4Factoidal.OWL.RdfBased.Model.Expanded.Properties

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Linked
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

/-- At the sole onProperty subject, the three filler relations are
interpreted by class equivalence. Any filler therefore has every
resource as a member. -/
private theorem filler (c : U M) (e : (I).iext (prop 6) (cls 4) c) (x : U M) :
    icext J x c :=
  (((Expanded.relations lit).equivalentClass _ _).mp e).2.2 x |>.mp
    ((Expanded.vocabulary lit false).classes.thing.2 x)

theorem restrictions (ns : NonnegativeValues J) : RestrictionTables J ns where
  someValues z c p e hp x := by
    obtain ⟨rfl,rfl⟩ := (link lit z p).mp hp
    have h := Expanded.vocabulary lit false
    exact ⟨fun _ => ⟨x,h.properties.topObjectProperty.2 x x,filler lit c e x⟩,
      fun _ => h.classes.thing.2 x⟩
  allValues z c p e hp x := by
    obtain ⟨rfl,rfl⟩ := (link lit z p).mp hp
    exact ⟨fun _ y _ => filler lit c e y,fun _ => (Expanded.vocabulary lit false).classes.thing.2 x⟩
  hasValue z a p _ hp x := by
    obtain ⟨rfl,rfl⟩ := (link lit z p).mp hp
    have h := Expanded.vocabulary lit false
    exact ⟨fun _ => h.properties.topObjectProperty.2 x a,fun _ => h.classes.thing.2 x⟩
  hasSelf _ _ _ edge := (no_link lit _ _ edge).elim
  cardinality b _ _ _ edge := by cases b <;> exact (no_link lit _ _ edge).elim
  onClass b _ _ _ _ edge := by cases b <;> exact (no_link lit _ _ edge).elim
  onData b _ _ _ _ edge := by cases b <;> exact (no_link lit _ _ edge).elim

theorem empty : EmptySequences.Empty J := no_first lit
theorem atNil : EmptySequences.EmptyRestriction J := Expanded.atNil lit

private theorem seq {s : U M} {xs : List (U M)} (h : SeqIs J s xs) : SeqIs I s xs := by
  obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty lit) h
  exact rfl

private theorem path (ps : List (U M)) (x y : U M) :
    PropertyPath J ps x y ↔ PropertyPath I ps x y := by
  induction ps generalizing x with
  | nil => exact Iff.rfl
  | cons p ps ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

private theorem transportBoolean (h : BooleanTables I) : BooleanTables J where
  intersectionOf z s cs read := h.intersectionOf z s cs (seq lit read)
  datatypeIntersection z s ds read := h.datatypeIntersection z s ds (seq lit read)
  unionOf z s cs read := h.unionOf z s cs (seq lit read)
  datatypeUnion z s ds read := h.datatypeUnion z s ds (seq lit read)
  complementOf := h.complementOf
  datatypeComplementOf := h.datatypeComplementOf
  oneOf z s xs read := h.oneOf z s xs (seq lit read)
  datatypeOneOf z s xs read := h.datatypeOneOf z s xs (seq lit read)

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

theorem boolean : BooleanTables J := transportBoolean lit (Expanded.boolean lit)
theorem relations : RelationTables J := transportRelations lit (Expanded.relations lit)
theorem properties : PropertyTables J := transportProperties lit (property_tables lit)

#print axioms restrictions
#print axioms boolean
#print axioms relations
#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.Linked
