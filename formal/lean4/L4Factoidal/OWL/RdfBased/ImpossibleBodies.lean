/-
Contradictions proved directly from OWL 2 RDF-Based Semantics.
An impossible body is an implication with conclusion False. Each
proof below works for every valuation into the resource domain.
-/
import L4Factoidal.OWL.RdfBased.LawSearch
import L4Factoidal.OWL.RdfBased.PropertyConsequences

namespace L4Factoidal.OWL.RdfBased.ResourceLaw
open L4Factoidal.RDF RL SharedRestrictionCheck

structure Impossible where
  body : List Atom
  refute : ∀ {i : RDF.Interp} {p : Parameters i}, SemanticTables i p → ∀ ρ : Nat → i.idom,
    Implies i ρ False body

/-- Tables 5.2 and 5.3. Neither bottom property has edges. -/
def emptyExtensions : List Impossible := [
  ⟨[⟨a,.iri owlBottomObjectProperty,b⟩], by
    intro i p h ρ edge
    exact h.vocabulary.properties.bottomObjectProperty.2 _ _ edge⟩,
  ⟨[⟨a,.iri owlBottomDataProperty,b⟩], by
    intro i p h ρ edge
    exact h.vocabulary.properties.bottomDataProperty.2 _ _ edge⟩,
  ⟨[⟨.iri owlThing,.iri owlEquivalentClass,.iri owlNothing⟩], by
    intro i p h ρ eq
    have same := ((h.relations.equivalentClass _ _).mp eq).2.2
    exact h.vocabulary.classes.nothing.2 _ ((same _).mp (h.vocabulary.classes.thing.2 i.idomWit))⟩,
  ⟨[⟨.iri owlNothing,.iri owlEquivalentClass,.iri owlThing⟩], by
    intro i p h ρ eq
    have same := ((h.relations.equivalentClass _ _).mp eq).2.2
    exact h.vocabulary.classes.nothing.2 _ ((same _).mpr (h.vocabulary.classes.thing.2 i.idomWit))⟩,
  ⟨[⟨.iri owlThing,.iri rdfsSubClassOf,.iri owlNothing⟩], by
    intro i p h ρ sub
    have incl := ((h.relations.subClassOf _ _).mp sub).2.2
    exact h.vocabulary.classes.nothing.2 _ (incl _ (h.vocabulary.classes.thing.2 i.idomWit))⟩
]

/-- Table 5.6 requires both a filler and a property. In particular an
owl:someValuesFrom triple on its own need not impose a restriction. -/
def emptyRestrictions : List Impossible := [
  ⟨[⟨a,.iri owlHasSelf,b⟩,⟨a,.iri owlOnProperty,.iri rdfType⟩,⟨c,.iri owlComplementOf,a⟩],by
    intro i p h ρ self onP comp
    exact PropertyConsequences.no_self_complement h self onP comp⟩,
  ⟨[⟨a,.iri owlSomeValuesFrom,.iri owlNothing⟩,⟨a,.iri owlOnProperty,b⟩,⟨c,.iri rdfType,a⟩], by
    intro i p h ρ sv op mem
    obtain ⟨_,_,absurd⟩ := (h.restrictions.someValues _ _ _ sv op _).mp mem
    exact h.vocabulary.classes.nothing.2 _ absurd⟩,
  ⟨[⟨a,.iri owlOnProperty,.iri owlBottomObjectProperty⟩,⟨a,.iri owlSomeValuesFrom,b⟩,
     ⟨c,.iri rdfType,a⟩], by
    intro i p h ρ op sv mem
    obtain ⟨_,edge,_⟩ := (h.restrictions.someValues _ _ _ sv op _).mp mem
    exact h.vocabulary.properties.bottomObjectProperty.2 _ _ edge⟩,
  ⟨[⟨a,.iri owlOnProperty,.iri owlBottomDataProperty⟩,⟨a,.iri owlSomeValuesFrom,b⟩,
     ⟨c,.iri rdfType,a⟩], by
    intro i p h ρ op sv mem
    obtain ⟨_,edge,_⟩ := (h.restrictions.someValues _ _ _ sv op _).mp mem
    exact h.vocabulary.properties.bottomDataProperty.2 _ _ edge⟩,
  ⟨[⟨a,.iri owlOnProperty,.iri VocabularyTables.owlTopObjectProperty⟩,
     ⟨a,.iri owlSomeValuesFrom,.iri owlThing⟩,⟨b,.iri owlComplementOf,a⟩,⟨c,.iri rdfType,b⟩], by
    intro i p h ρ op sv comp mem
    have outside := (((h.boolean.complementOf _ _).mp comp).2.2 _).mp mem
    exact outside ((h.restrictions.someValues _ _ _ sv op _).mpr
      ⟨i.idomWit,h.vocabulary.properties.topObjectProperty.2 _ _,h.vocabulary.classes.thing.2 _⟩)⟩
]

/-- Tables 5.9 and 5.13. Disjointness plus equivalence or the
simultaneous symmetry conditions only force an empty extension.
The indicated edge or membership witnesses non-emptiness. -/
def relationConflicts : List Impossible := [
  ⟨[⟨a,.iri owlDifferentFrom,a⟩], by
    intro i p h ρ edge
    exact (h.relations.differentFrom _ _).mp edge rfl⟩,
  ⟨[⟨a,.iri owlDifferentFrom,b⟩,⟨b,.iri owlSameAs,a⟩], by
    intro i p h ρ ne eq
    exact (h.relations.differentFrom _ _).mp ne ((h.relations.sameAs _ _).mp eq).symm⟩,
  ⟨[⟨a,.iri owlDisjointWith,b⟩,⟨a,.iri owlEquivalentClass,b⟩,⟨c,.iri rdfType,a⟩], by
    intro i p h ρ dis eq mem
    have both := ((h.relations.equivalentClass _ _).mp eq).2.2
    exact ((h.relations.disjointWith _ _).mp dis).2.2 _ mem ((both _).mp mem)⟩,
  ⟨[⟨a,.iri owlPropertyDisjointWith,b⟩,⟨a,.iri owlEquivalentProperty,b⟩,⟨c,a,d⟩], by
    intro i p h ρ dis eq edge
    have both := ((h.relations.equivalentProperty _ _).mp eq).2.2
    exact ((h.relations.propertyDisjointWith _ _).mp dis).2.2 _ _ edge ((both _ _).mp edge)⟩,
  ⟨[⟨a,.iri rdfType,.iri owlAsymmetricProperty⟩,⟨a,.iri rdfType,.iri owlSymmetricProperty⟩,
     ⟨b,a,c⟩], by
    intro i p h ρ asym sym edge
    exact ((h.properties.asymmetric _).mp asym).2 _ _ edge
      (((h.properties.symmetric _).mp sym).2 _ _ edge)⟩,
  ⟨[⟨a,.iri rdfType,.iri owlIrreflexiveProperty⟩,⟨a,.iri rdfType,.iri owlReflexiveProperty⟩], by
    intro i p h ρ irr refl
    exact ((h.properties.irreflexive _).mp irr).2 i.idomWit
      (((h.properties.reflexive _).mp refl).2 _)⟩
]

def conflicts := emptyExtensions ++ emptyRestrictions ++ relationConflicts

def refuted (patterns : List Impossible) (xs : List Triple) : Bool :=
  patterns.any fun law => findBody xs law.body (fun _ => none)

theorem refuted_congr (patterns : List Impossible) {xs ys : List Triple}
    (same : ∀ t, t ∈ xs ↔ t ∈ ys) : refuted patterns xs = refuted patterns ys := by
  unfold refuted
  simp only [body_congr same]

theorem inconsistent {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {patterns : List Impossible} {xs : List Triple} (ok : refuted patterns xs = true)
    (hx : resourceOnly xs = true) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 xs hx) := by
  rintro ⟨v,i,l,p,e,sem,sat⟩
  have model := ((sem.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hx l)).mp
    (sat _ rfl)).2
  rw [project_resource] at model
  obtain ⟨α,holds⟩ := model
  obtain ⟨law,_,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨ρ,_,applyBody⟩ := body_sound holds _ hit
  exact applyBody False (law.refute sem.tables ρ)

#print axioms conflicts
#print axioms refuted_congr
#print axioms inconsistent
end L4Factoidal.OWL.RdfBased.ResourceLaw
