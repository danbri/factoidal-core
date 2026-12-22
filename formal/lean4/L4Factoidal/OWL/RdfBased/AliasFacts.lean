/-
Ground consequences of OWL 2 RDF-Based Semantics, second edition,
Tables 5.1–5.3, 5.8–5.9 and 5.12–5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The universal class, identity relation and empty data property supply
useful denotations for fresh names. These facts hold in every model
of the tables. Existence of an interpretation for a chosen datatype
map, vocabulary coverage and the extension to fresh names are separate
obligations for a consistency proof.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.RDF.Interpretation

namespace L4Factoidal.OWL.RdfBased.AliasFacts
open L4Factoidal.RDF RL

private structure Fact where
  s : WfIri
  p : WfIri
  o : WfIri
  holds : ∀ {i : RDF.Interp} {params : Parameters i}, SemanticTables i params →
    i.iext (i.iIri p) (i.iIri s) (i.iIri o)

private def Fact.triple (t : Fact) : Triple := ⟨.iri t.s,t.p,.iri t.o⟩

private def universal : List Fact :=
  [ ⟨owlThing, rdfType, RDFS.rdfsClass, fun h => h.vocabulary.classes.thing.1⟩,
    ⟨owlThing, rdfType, owlClass, fun h =>
      (h.vocabulary.classes.cls.2 _).mpr h.vocabulary.classes.thing.1⟩,
    ⟨owlThing, rdfType, owlThing, fun h => h.vocabulary.classes.thing.2 _⟩,
    ⟨owlThing, owlSameAs, owlThing, fun h => h.relations.sameAsReflexive _⟩,
    ⟨owlThing, rdfsSubClassOf, owlThing, by
      intro i p h
      have hc := h.vocabulary.classes.thing.1
      exact (h.relations.subClassOf _ _).mpr ⟨hc,hc,fun _ hx => hx⟩⟩,
    ⟨owlThing, owlEquivalentClass, owlThing, by
      intro i p h
      have hc := h.vocabulary.classes.thing.1
      exact (h.relations.equivalentClass _ _).mpr ⟨hc,hc,fun _ => Iff.rfl⟩⟩ ]

/-- Both properties have the universal class as a domain and a range.
Table 5.8 expresses containment, so an empty extension also suffices. -/
private def property (u : WfIri)
    (ip : ∀ {i : RDF.Interp} {p : Parameters i}, SemanticTables i p →
      icext i (i.iIri u) (i.iIri RDFS.rdfProperty)) : List Fact :=
  [ ⟨u, rdfType, RDFS.rdfProperty, fun h => ip h⟩,
    ⟨u, rdfType, owlObjectProperty, fun h =>
      (h.vocabulary.classes.objectProperty.2 _).mpr (ip h)⟩,
    ⟨u, rdfType, owlThing, fun h => h.vocabulary.classes.thing.2 _⟩,
    ⟨u, owlSameAs, u, fun h => h.relations.sameAsReflexive _⟩,
    ⟨u, rdfsSubPropertyOf, u, fun h =>
      (h.relations.subPropertyOf _ _).mpr ⟨ip h,ip h,fun _ _ hx => hx⟩⟩,
    ⟨u, owlEquivalentProperty, u, fun h =>
      (h.relations.equivalentProperty _ _).mpr ⟨ip h,ip h,fun _ _ => Iff.rfl⟩⟩,
    ⟨u, rdfsDomain, owlThing, fun h =>
      (h.relations.domain _ _).mpr
        ⟨ip h,h.vocabulary.classes.thing.1,fun x _ _ => h.vocabulary.classes.thing.2 x⟩⟩,
    ⟨u, rdfsRange, owlThing, fun h =>
      (h.relations.range _ _).mpr
        ⟨ip h,h.vocabulary.classes.thing.1,fun _ y _ => h.vocabulary.classes.thing.2 y⟩⟩ ]

private theorem identityProperty {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p) :
    icext i (i.iIri owlSameAs) (i.iIri RDFS.rdfProperty) :=
  h.vocabulary.properties.sameAs.1

private def identityFacts : List Fact :=
  property owlSameAs identityProperty ++
  [ ⟨owlSameAs, rdfType, owlFunctionalProperty, by
      intro i p h
      refine (h.properties.functional _).mpr ⟨identityProperty h,?_⟩
      intro x y z xy xz
      exact ((h.relations.sameAs x y).mp xy).symm.trans ((h.relations.sameAs x z).mp xz)⟩,
    ⟨owlSameAs, rdfType, owlInverseFunctionalProperty, by
      intro i p h
      refine (h.properties.inverseFunctional _).mpr ⟨identityProperty h,?_⟩
      intro x y z xz yz
      exact ((h.relations.sameAs x z).mp xz).trans ((h.relations.sameAs y z).mp yz).symm⟩,
    ⟨owlSameAs, rdfType, owlReflexiveProperty, fun h =>
      (h.properties.reflexive _).mpr ⟨identityProperty h,h.relations.sameAsReflexive⟩⟩,
    ⟨owlSameAs, rdfType, owlSymmetricProperty, by
      intro i p h
      refine (h.properties.symmetric _).mpr ⟨identityProperty h,?_⟩
      intro x y xy
      exact (h.relations.sameAs y x).mpr ((h.relations.sameAs x y).mp xy).symm⟩,
    ⟨owlSameAs, rdfType, owlTransitiveProperty, by
      intro i p h
      refine (h.properties.transitive _).mpr ⟨identityProperty h,?_⟩
      intro x y z xy yz
      exact (h.relations.sameAs x z).mpr
        (((h.relations.sameAs x y).mp xy).trans ((h.relations.sameAs y z).mp yz))⟩,
    ⟨owlSameAs, owlInverseOf, owlSameAs, by
      intro i p h
      refine (h.properties.inverse _ _).mpr ⟨identityProperty h,identityProperty h,?_⟩
      intro x y
      exact (h.relations.sameAs x y).trans (eq_comm.trans (h.relations.sameAs y x).symm)⟩ ]

private theorem emptyProperty {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p) :
    icext i (i.iIri owlBottomDataProperty) (i.iIri RDFS.rdfProperty) :=
  (h.vocabulary.parts.dataProperty _ h.vocabulary.properties.bottomDataProperty.1).1

/-- The empty property is disjoint even from itself. No assertion of
distinct names or distinct denotations follows from that fact. -/
private def emptyFacts : List Fact :=
  property owlBottomDataProperty emptyProperty ++
  [ ⟨owlBottomDataProperty, rdfType, owlDatatypeProperty, fun h =>
      h.vocabulary.properties.bottomDataProperty.1⟩,
    ⟨owlBottomDataProperty, rdfType, owlFunctionalProperty, fun h =>
      (h.properties.functional _).mpr ⟨emptyProperty h,
        fun x y _ xy => (h.vocabulary.properties.bottomDataProperty.2 x y xy).elim⟩⟩,
    ⟨owlBottomDataProperty, rdfType, owlInverseFunctionalProperty, fun h =>
      (h.properties.inverseFunctional _).mpr ⟨emptyProperty h,
        fun x _ z xz => (h.vocabulary.properties.bottomDataProperty.2 x z xz).elim⟩⟩,
    ⟨owlBottomDataProperty, rdfType, owlIrreflexiveProperty, fun h =>
      (h.properties.irreflexive _).mpr
        ⟨emptyProperty h,fun x => h.vocabulary.properties.bottomDataProperty.2 x x⟩⟩,
    ⟨owlBottomDataProperty, rdfType, owlSymmetricProperty, fun h =>
      (h.properties.symmetric _).mpr ⟨emptyProperty h,
        fun x y xy => (h.vocabulary.properties.bottomDataProperty.2 x y xy).elim⟩⟩,
    ⟨owlBottomDataProperty, rdfType, owlAsymmetricProperty, fun h =>
      (h.properties.asymmetric _).mpr ⟨emptyProperty h,
        fun x y xy => (h.vocabulary.properties.bottomDataProperty.2 x y xy).elim⟩⟩,
    ⟨owlBottomDataProperty, rdfType, owlTransitiveProperty, fun h =>
      (h.properties.transitive _).mpr ⟨emptyProperty h,
        fun x y _ xy => (h.vocabulary.properties.bottomDataProperty.2 x y xy).elim⟩⟩,
    ⟨owlBottomDataProperty, owlInverseOf, owlBottomDataProperty, by
      intro i p h
      have empty := h.vocabulary.properties.bottomDataProperty.2
      exact (h.properties.inverse _ _).mpr ⟨emptyProperty h,emptyProperty h,
        fun x y => ⟨fun xy => (empty x y xy).elim,fun yx => (empty y x yx).elim⟩⟩⟩,
    ⟨owlBottomDataProperty, rdfsSubPropertyOf, owlSameAs, fun h =>
      (h.relations.subPropertyOf _ _).mpr ⟨emptyProperty h,identityProperty h,
        fun x y xy => (h.vocabulary.properties.bottomDataProperty.2 x y xy).elim⟩⟩,
    ⟨owlBottomDataProperty, owlPropertyDisjointWith, owlBottomDataProperty, fun h =>
      (h.relations.propertyDisjointWith _ _).mpr ⟨emptyProperty h,emptyProperty h,
        fun x y xy _ => h.vocabulary.properties.bottomDataProperty.2 x y xy⟩⟩,
    ⟨owlBottomDataProperty, owlPropertyDisjointWith, owlSameAs, fun h =>
      (h.relations.propertyDisjointWith _ _).mpr ⟨emptyProperty h,identityProperty h,
        fun x y xy _ => h.vocabulary.properties.bottomDataProperty.2 x y xy⟩⟩,
    ⟨owlSameAs, owlPropertyDisjointWith, owlBottomDataProperty, fun h =>
      (h.relations.propertyDisjointWith _ _).mpr ⟨identityProperty h,emptyProperty h,
        fun x y _ xy => h.vocabulary.properties.bottomDataProperty.2 x y xy⟩⟩ ]

/-- A finite presentation. The denoted graph uses set membership. -/
def facts : List Triple := (universal ++ identityFacts ++ emptyFacts).map Fact.triple

theorem sound {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    (α : BnodeAssignment i.idom) : GraphDen.HoldsAll i α (.ofList facts) := by
  intro t ht
  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp ((GraphDen.mem_ofList t facts).mp ht)
  exact entry.holds h

theorem fixed : ∀ t ∈ facts, (∃ u, t.s = .iri u) ∧ ∃ w, t.o = .iri w := by
  intro t ht
  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨⟨entry.s,rfl⟩,entry.o,rfl⟩

/-! ## Additional consequences for the empty class -/

/-- Disjointness concerns class extensions. Two disjoint classes
can coincide if their extension is empty. The empty property also
has the empty class as a range, by containment in Table 5.8. -/
private def emptyClass : List Fact :=
  [ ⟨owlNothing, rdfType, owlClass, fun h =>
      (h.vocabulary.classes.cls.2 _).mpr h.vocabulary.classes.nothing.1⟩,
    ⟨owlNothing, owlDisjointWith, owlNothing, fun h =>
      (h.relations.disjointWith _ _).mpr
        ⟨h.vocabulary.classes.nothing.1,h.vocabulary.classes.nothing.1,
          fun x hx _ => h.vocabulary.classes.nothing.2 x hx⟩⟩,
    ⟨owlThing, owlDisjointWith, owlNothing, fun h =>
      (h.relations.disjointWith _ _).mpr
        ⟨h.vocabulary.classes.thing.1,h.vocabulary.classes.nothing.1,
          fun x _ hx => h.vocabulary.classes.nothing.2 x hx⟩⟩,
    ⟨owlNothing, owlDisjointWith, owlThing, fun h =>
      (h.relations.disjointWith _ _).mpr
        ⟨h.vocabulary.classes.nothing.1,h.vocabulary.classes.thing.1,
          fun x hx _ => h.vocabulary.classes.nothing.2 x hx⟩⟩,
    ⟨owlBottomDataProperty, rdfsRange, owlNothing, fun h =>
      (h.relations.range _ _).mpr
        ⟨emptyProperty h,h.vocabulary.classes.nothing.1,
          fun x y xy => (h.vocabulary.properties.bottomDataProperty.2 x y xy).elim⟩⟩ ]

/-- A separate presentation keeps the original candidate order and
search space available to clients that rely on them. -/
def extended : List Triple := facts ++ emptyClass.map Fact.triple

theorem soundExtended {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    (α : BnodeAssignment i.idom) : GraphDen.HoldsAll i α (.ofList extended) := by
  intro t ht
  rcases List.mem_append.mp ((GraphDen.mem_ofList _ _).mp ht) with old | extra
  · exact sound h α t old
  · obtain ⟨entry,_,rfl⟩ := List.mem_map.mp extra
    exact entry.holds h

/-! ## Controls -/

#guard facts.eraseDups.length == facts.length
#guard extended.eraseDups.length == extended.length
#guard !facts.contains ⟨.iri owlNothing,owlDisjointWith,.iri owlNothing⟩
#guard extended.contains ⟨.iri owlNothing,owlDisjointWith,.iri owlNothing⟩
#guard !extended.contains ⟨.iri owlThing,owlDisjointWith,.iri owlThing⟩
#guard facts.contains ⟨.iri owlThing,owlSameAs,.iri owlThing⟩
#guard facts.contains ⟨.iri owlSameAs,owlInverseOf,.iri owlSameAs⟩
#guard facts.contains ⟨.iri owlBottomDataProperty,rdfType,.iri owlDatatypeProperty⟩
#guard !facts.contains ⟨.iri owlBottomDataProperty,rdfType,.iri owlReflexiveProperty⟩

/-- The empty data property cannot stand in for a reflexive relation.
The counterexample to reflexivity uses nonemptiness of IR. -/
theorem empty_not_reflexive {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p) :
    ¬ icext i (i.iIri owlBottomDataProperty) (i.iIri owlReflexiveProperty) := by
  intro hr
  exact h.vocabulary.properties.bottomDataProperty.2 i.idomWit i.idomWit
    (((h.properties.reflexive _).mp hr).2 i.idomWit)

#print axioms sound
#print axioms soundExtended
#print axioms fixed
#print axioms empty_not_reflexive
end L4Factoidal.OWL.RdfBased.AliasFacts
