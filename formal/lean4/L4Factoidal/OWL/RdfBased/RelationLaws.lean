/-
Consequences of OWL 2 RDF-Based Semantics, second edition, Tables
5.8–5.9, with the typing conditions from Tables 5.1–5.2.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

These are universally quantified implications over resources. Only
owl:sameAs licenses unrestricted replacement. Class and property
equivalence preserve the respective extensions, without identifying
their names or the resources denoted by them.
-/
import L4Factoidal.OWL.RdfBased.ResourceLaw

namespace L4Factoidal.OWL.RdfBased.ResourceLaw
open L4Factoidal.RDF RL

private abbrev member (x : Symbol) (ty : WfIri) : Atom := ⟨x,.iri rdfType,.iri ty⟩
private abbrev cls (x : Symbol) := member x RDFS.rdfsClass
private abbrev prop (x : Symbol) := member x RDFS.rdfProperty
private abbrev subClass (x y : Symbol) : Atom := ⟨x,.iri rdfsSubClassOf,y⟩
private abbrev subProp (x y : Symbol) : Atom := ⟨x,.iri rdfsSubPropertyOf,y⟩
private abbrev equivClass (x y : Symbol) : Atom := ⟨x,.iri owlEquivalentClass,y⟩
private abbrev equivProp (x y : Symbol) : Atom := ⟨x,.iri owlEquivalentProperty,y⟩
private abbrev disjointClass (x y : Symbol) : Atom := ⟨x,.iri owlDisjointWith,y⟩
private abbrev disjointProp (x y : Symbol) : Atom := ⟨x,.iri owlPropertyDisjointWith,y⟩
private abbrev same (x y : Symbol) : Atom := ⟨x,.iri owlSameAs,y⟩
private abbrev different (x y : Symbol) : Atom := ⟨x,.iri owlDifferentFrom,y⟩
private abbrev domainOf (x y : Symbol) : Atom := ⟨x,.iri rdfsDomain,y⟩
private abbrev rangeOf (x y : Symbol) : Atom := ⟨x,.iri rdfsRange,y⟩

/-! ## Identity and distinctness -/

private def identityLaws : List Law :=
  [ ⟨[], same a a, by
      intro i p h ρ
      exact h.relations.sameAsReflexive (ρ 0)⟩,
    ⟨[same a b], same b a, by
      intro i p h ρ ab
      exact (h.relations.sameAs (ρ 1) (ρ 0)).mpr ((h.relations.sameAs _ _).mp ab).symm⟩,
    ⟨[same a b, same b c], same a c, by
      intro i p h ρ ab bc
      exact (h.relations.sameAs (ρ 0) (ρ 2)).mpr
        (((h.relations.sameAs _ _).mp ab).trans ((h.relations.sameAs _ _).mp bc))⟩,
    ⟨[different a b], different b a, by
      intro i p h ρ ab
      exact h.relations.differentFromSymmetric (ρ 0) (ρ 1) ab⟩,
    ⟨[same a b, ⟨a,c,d⟩], ⟨b,c,d⟩, by
      intro i p h ρ ab edge
      exact (congrArg (fun x => i.iext (ρ 2) x (ρ 3)) ((h.relations.sameAs _ _).mp ab)).mp edge⟩,
    ⟨[same a b, ⟨b,c,d⟩], ⟨a,c,d⟩, by
      intro i p h ρ ab edge
      exact (congrArg (fun x => i.iext (ρ 2) x (ρ 3)) ((h.relations.sameAs _ _).mp ab)).mpr edge⟩,
    ⟨[same a b, ⟨c,a,d⟩], ⟨c,b,d⟩, by
      intro i p h ρ ab edge
      exact (congrArg (fun x => i.iext x (ρ 2) (ρ 3)) ((h.relations.sameAs _ _).mp ab)).mp edge⟩,
    ⟨[same a b, ⟨c,b,d⟩], ⟨c,a,d⟩, by
      intro i p h ρ ab edge
      exact (congrArg (fun x => i.iext x (ρ 2) (ρ 3)) ((h.relations.sameAs _ _).mp ab)).mpr edge⟩,
    ⟨[same a b, ⟨c,d,a⟩], ⟨c,d,b⟩, by
      intro i p h ρ ab edge
      exact (congrArg (i.iext (ρ 3) (ρ 2)) ((h.relations.sameAs _ _).mp ab)).mp edge⟩,
    ⟨[same a b, ⟨c,d,b⟩], ⟨c,d,a⟩, by
      intro i p h ρ ab edge
      exact (congrArg (i.iext (ρ 3) (ρ 2)) ((h.relations.sameAs _ _).mp ab)).mpr edge⟩ ]

/-! ## Class membership, inclusions and equivalences -/

private def classBounds (ty : WfIri)
    (typed : ∀ {i : RDF.Interp} {p : Parameters i}, SemanticTables i p →
      ∀ x, icext i x (i.iIri ty) → icext i x (i.iIri RDFS.rdfsClass)) : List Law :=
  [ ⟨[member a ty], subClass a a, by
      intro i p h ρ ha
      have hc := typed h (ρ 0) ha
      exact (h.relations.subClassOf _ _).mpr ⟨hc,hc,fun _ hx => hx⟩⟩,
    ⟨[member a ty], equivClass a a, by
      intro i p h ρ ha
      have hc := typed h (ρ 0) ha
      exact (h.relations.equivalentClass _ _).mpr ⟨hc,hc,fun _ => Iff.rfl⟩⟩,
    ⟨[member a ty], subClass a (.iri owlThing), by
      intro i p h ρ ha
      have top := h.vocabulary.classes.thing
      exact (h.relations.subClassOf _ _).mpr ⟨typed h _ ha,top.1,fun x _ => top.2 x⟩⟩,
    ⟨[member a ty], subClass (.iri owlNothing) a, by
      intro i p h ρ ha
      have bot := h.vocabulary.classes.nothing
      exact (h.relations.subClassOf _ _).mpr
        ⟨bot.1,typed h _ ha,fun x hx => (bot.2 x hx).elim⟩⟩ ]

private def classLaws : List Law :=
  [ ⟨[], member a owlThing, by
      intro i p h ρ
      exact h.vocabulary.classes.thing.2 (ρ 0)⟩,
    ⟨[], member (.iri owlThing) owlClass, by
      intro i p h ρ
      exact (h.vocabulary.classes.cls.2 _).mpr h.vocabulary.classes.thing.1⟩,
    ⟨[], member (.iri owlNothing) owlClass, by
      intro i p h ρ
      exact (h.vocabulary.classes.cls.2 _).mpr h.vocabulary.classes.nothing.1⟩,
    ⟨[cls a], member a owlClass, by
      intro i p h ρ ha
      exact (h.vocabulary.classes.cls.2 _).mpr ha⟩,
    ⟨[member a owlClass], cls a, by
      intro i p h ρ ha
      exact (h.vocabulary.classes.cls.2 _).mp ha⟩,
    ⟨[subClass a b], cls a, by
      intro i p h ρ ab
      exact ((h.relations.subClassOf _ _).mp ab).1⟩,
    ⟨[subClass a b], cls b, by
      intro i p h ρ ab
      exact ((h.relations.subClassOf _ _).mp ab).2.1⟩,
    ⟨[subClass a b, ⟨c,.iri rdfType,a⟩], ⟨c,.iri rdfType,b⟩, by
      intro i p h ρ ab ca
      exact ((h.relations.subClassOf _ _).mp ab).2.2 _ ca⟩,
    ⟨[subClass a b, subClass b c], subClass a c, by
      intro i p h ρ ab bc
      obtain ⟨ha,_,inc⟩ := (h.relations.subClassOf _ _).mp ab
      obtain ⟨_,hc,inc'⟩ := (h.relations.subClassOf _ _).mp bc
      exact (h.relations.subClassOf _ _).mpr ⟨ha,hc,fun x hx => inc' x (inc x hx)⟩⟩,
    ⟨[subClass a b, subClass b a], equivClass a b, by
      intro i p h ρ ab ba
      exact h.relations.mutualSubclassEquivalent _ _ ab ba⟩ ]

private def equivalentClassLaws : List Law :=
  [ ⟨[equivClass a b], cls a, by
      intro i p h ρ ab
      exact ((h.relations.equivalentClass _ _).mp ab).1⟩,
    ⟨[equivClass a b], cls b, by
      intro i p h ρ ab
      exact ((h.relations.equivalentClass _ _).mp ab).2.1⟩,
    ⟨[equivClass a b], subClass a b, by
      intro i p h ρ ab
      exact (h.relations.condEquivalentClass _ _ ab).1⟩,
    ⟨[equivClass a b], subClass b a, by
      intro i p h ρ ab
      exact (h.relations.condEquivalentClass _ _ ab).2⟩,
    ⟨[equivClass a b], equivClass b a, by
      intro i p h ρ ab
      exact h.relations.equivalentClassSymmetric _ _ ab⟩,
    ⟨[equivClass a b, equivClass b c], equivClass a c, by
      intro i p h ρ ab bc
      obtain ⟨ha,_,eq⟩ := (h.relations.equivalentClass _ _).mp ab
      obtain ⟨_,hc,eq'⟩ := (h.relations.equivalentClass _ _).mp bc
      exact (h.relations.equivalentClass _ _).mpr ⟨ha,hc,fun x => (eq x).trans (eq' x)⟩⟩,
    ⟨[equivClass a b, ⟨c,.iri rdfType,a⟩], ⟨c,.iri rdfType,b⟩, by
      intro i p h ρ ab ca
      exact (((h.relations.equivalentClass _ _).mp ab).2.2 _).mp ca⟩,
    ⟨[equivClass a b, ⟨c,.iri rdfType,b⟩], ⟨c,.iri rdfType,a⟩, by
      intro i p h ρ ab cb
      exact (((h.relations.equivalentClass _ _).mp ab).2.2 _).mpr cb⟩,
    ⟨[subClass a b, equivClass b c], subClass a c, by
      intro i p h ρ ab bc
      obtain ⟨ha,_,inc⟩ := (h.relations.subClassOf _ _).mp ab
      obtain ⟨_,hc,eq⟩ := (h.relations.equivalentClass _ _).mp bc
      exact (h.relations.subClassOf _ _).mpr ⟨ha,hc,fun x hx => (eq x).mp (inc x hx)⟩⟩,
    ⟨[subClass a b, equivClass a c], subClass c b, by
      intro i p h ρ ab ac
      obtain ⟨_,hb,inc⟩ := (h.relations.subClassOf _ _).mp ab
      obtain ⟨_,hc,eq⟩ := (h.relations.equivalentClass _ _).mp ac
      exact (h.relations.subClassOf _ _).mpr ⟨hc,hb,fun x hx => inc x ((eq x).mpr hx)⟩⟩ ]

/-! ## Property membership, inclusions and equivalences -/

private def propertyBounds (ty : WfIri)
    (typed : ∀ {i : RDF.Interp} {p : Parameters i}, SemanticTables i p →
      ∀ x, icext i x (i.iIri ty) → icext i x (i.iIri RDFS.rdfProperty)) : List Law :=
  [ ⟨[member a ty], subProp a a, by
      intro i p h ρ ha
      have hp := typed h (ρ 0) ha
      exact (h.relations.subPropertyOf _ _).mpr ⟨hp,hp,fun _ _ hx => hx⟩⟩,
    ⟨[member a ty], equivProp a a, by
      intro i p h ρ ha
      have hp := typed h (ρ 0) ha
      exact (h.relations.equivalentProperty _ _).mpr ⟨hp,hp,fun _ _ => Iff.rfl⟩⟩ ]

private def propertyRelationLaws : List Law :=
  [ ⟨[prop a], member a owlObjectProperty, by
      intro i p h ρ ha
      exact (h.vocabulary.classes.objectProperty.2 _).mpr ha⟩,
    ⟨[member a owlObjectProperty], prop a, by
      intro i p h ρ ha
      exact (h.vocabulary.classes.objectProperty.2 _).mp ha⟩,
    ⟨[member a owlDatatypeProperty], prop a, by
      intro i p h ρ ha
      exact (h.vocabulary.parts.dataProperty _ ha).1⟩,
    ⟨[subProp a b], prop a, by
      intro i p h ρ ab
      exact ((h.relations.subPropertyOf _ _).mp ab).1⟩,
    ⟨[subProp a b], prop b, by
      intro i p h ρ ab
      exact ((h.relations.subPropertyOf _ _).mp ab).2.1⟩,
    ⟨[subProp a b, ⟨c,a,d⟩], ⟨c,b,d⟩, by
      intro i p h ρ ab ca
      exact ((h.relations.subPropertyOf _ _).mp ab).2.2 _ _ ca⟩,
    ⟨[subProp a b, subProp b c], subProp a c, by
      intro i p h ρ ab bc
      obtain ⟨ha,_,inc⟩ := (h.relations.subPropertyOf _ _).mp ab
      obtain ⟨_,hc,inc'⟩ := (h.relations.subPropertyOf _ _).mp bc
      exact (h.relations.subPropertyOf _ _).mpr ⟨ha,hc,fun x y hx => inc' x y (inc x y hx)⟩⟩,
    ⟨[subProp a b, subProp b a], equivProp a b, by
      intro i p h ρ ab ba
      exact h.relations.mutualSubpropertyEquivalent _ _ ab ba⟩ ]

private def equivalentPropertyLaws : List Law :=
  [ ⟨[equivProp a b], prop a, by
      intro i p h ρ ab
      exact ((h.relations.equivalentProperty _ _).mp ab).1⟩,
    ⟨[equivProp a b], prop b, by
      intro i p h ρ ab
      exact ((h.relations.equivalentProperty _ _).mp ab).2.1⟩,
    ⟨[equivProp a b], subProp a b, by
      intro i p h ρ ab
      exact (h.relations.condEquivalentProperty _ _ ab).1⟩,
    ⟨[equivProp a b], subProp b a, by
      intro i p h ρ ab
      exact (h.relations.condEquivalentProperty _ _ ab).2⟩,
    ⟨[equivProp a b], equivProp b a, by
      intro i p h ρ ab
      exact h.relations.equivalentPropertySymmetric _ _ ab⟩,
    ⟨[equivProp a b, equivProp b c], equivProp a c, by
      intro i p h ρ ab bc
      obtain ⟨ha,_,eq⟩ := (h.relations.equivalentProperty _ _).mp ab
      obtain ⟨_,hc,eq'⟩ := (h.relations.equivalentProperty _ _).mp bc
      exact (h.relations.equivalentProperty _ _).mpr ⟨ha,hc,fun x y => (eq x y).trans (eq' x y)⟩⟩,
    ⟨[equivProp a b, ⟨c,a,d⟩], ⟨c,b,d⟩, by
      intro i p h ρ ab ca
      exact (((h.relations.equivalentProperty _ _).mp ab).2.2 _ _).mp ca⟩,
    ⟨[equivProp a b, ⟨c,b,d⟩], ⟨c,a,d⟩, by
      intro i p h ρ ab cb
      exact (((h.relations.equivalentProperty _ _).mp ab).2.2 _ _).mpr cb⟩,
    ⟨[subProp a b, equivProp b c], subProp a c, by
      intro i p h ρ ab bc
      obtain ⟨ha,_,inc⟩ := (h.relations.subPropertyOf _ _).mp ab
      obtain ⟨_,hc,eq⟩ := (h.relations.equivalentProperty _ _).mp bc
      exact (h.relations.subPropertyOf _ _).mpr ⟨ha,hc,fun x y hx => (eq x y).mp (inc x y hx)⟩⟩,
    ⟨[subProp a b, equivProp a c], subProp c b, by
      intro i p h ρ ab ac
      obtain ⟨_,hb,inc⟩ := (h.relations.subPropertyOf _ _).mp ab
      obtain ⟨_,hc,eq⟩ := (h.relations.equivalentProperty _ _).mp ac
      exact (h.relations.subPropertyOf _ _).mpr ⟨hc,hb,fun x y hx => inc x y ((eq x y).mpr hx)⟩⟩ ]

/-! ## Domain and range -/

private def domainRangeLaws : List Law :=
  [ ⟨[domainOf a b], prop a, by
      intro i p h ρ ab
      exact ((h.relations.domain _ _).mp ab).1⟩,
    ⟨[domainOf a b], cls b, by
      intro i p h ρ ab
      exact ((h.relations.domain _ _).mp ab).2.1⟩,
    ⟨[rangeOf a b], prop a, by
      intro i p h ρ ab
      exact ((h.relations.range _ _).mp ab).1⟩,
    ⟨[rangeOf a b], cls b, by
      intro i p h ρ ab
      exact ((h.relations.range _ _).mp ab).2.1⟩,
    ⟨[domainOf a b, ⟨c,a,d⟩], ⟨c,.iri rdfType,b⟩, by
      intro i p h ρ ab edge
      exact h.relations.condDomain _ _ _ _ ab edge⟩,
    ⟨[rangeOf a b, ⟨c,a,d⟩], ⟨d,.iri rdfType,b⟩, by
      intro i p h ρ ab edge
      exact h.relations.condRange _ _ _ _ ab edge⟩,
    ⟨[domainOf a b, subClass b c], domainOf a c, by
      intro i p h ρ ab bc
      exact h.relations.domainSubclass _ _ _ ab bc⟩,
    ⟨[rangeOf a b, subClass b c], rangeOf a c, by
      intro i p h ρ ab bc
      exact h.relations.rangeSubclass _ _ _ ab bc⟩,
    ⟨[subProp a b, domainOf b c], domainOf a c, by
      intro i p h ρ ab bc
      exact h.relations.domainSubprop _ _ _ ab bc⟩,
    ⟨[subProp a b, rangeOf b c], rangeOf a c, by
      intro i p h ρ ab bc
      exact h.relations.rangeSubprop _ _ _ ab bc⟩ ]

/-! ## Disjointness

Two disjoint classes may coincide when both are empty. Deriving
inequality here uses witnesses of membership. For properties the
same argument concerns pairs, so one endpoint has to be shared. -/

private def disjointClassLaws : List Law :=
  [ ⟨[disjointClass a b], cls a, by
      intro i p h ρ ab
      exact ((h.relations.disjointWith _ _).mp ab).1⟩,
    ⟨[disjointClass a b], cls b, by
      intro i p h ρ ab
      exact ((h.relations.disjointWith _ _).mp ab).2.1⟩,
    ⟨[disjointClass a b], disjointClass b a, by
      intro i p h ρ ab
      exact h.relations.disjointWithSymmetric _ _ ab⟩,
    ⟨[subClass a b, disjointClass b c], disjointClass a c, by
      intro i p h ρ ab bc
      obtain ⟨ha,_,inc⟩ := (h.relations.subClassOf _ _).mp ab
      obtain ⟨_,hc,apart⟩ := (h.relations.disjointWith _ _).mp bc
      exact (h.relations.disjointWith _ _).mpr
        ⟨ha,hc,fun x hx => apart x (inc x hx)⟩⟩,
    ⟨[disjointClass a b, ⟨c,.iri rdfType,a⟩, ⟨d,.iri rdfType,b⟩], different c d, by
      intro i p h ρ ab ca db
      have apart := ((h.relations.disjointWith _ _).mp ab).2.2
      exact (h.relations.differentFrom (ρ 2) (ρ 3)).mpr fun eq =>
        apart (ρ 3) ((congrArg (fun x => icext i x (ρ 0)) eq).mp ca) db⟩ ]

private def disjointPropertyLaws : List Law :=
  [ ⟨[disjointProp a b], prop a, by
      intro i p h ρ ab
      exact ((h.relations.propertyDisjointWith _ _).mp ab).1⟩,
    ⟨[disjointProp a b], prop b, by
      intro i p h ρ ab
      exact ((h.relations.propertyDisjointWith _ _).mp ab).2.1⟩,
    ⟨[disjointProp a b], disjointProp b a, by
      intro i p h ρ ab
      exact h.relations.propertyDisjointWithSymmetric _ _ ab⟩,
    ⟨[subProp a b, disjointProp b c], disjointProp a c, by
      intro i p h ρ ab bc
      obtain ⟨ha,_,inc⟩ := (h.relations.subPropertyOf _ _).mp ab
      obtain ⟨_,hc,apart⟩ := (h.relations.propertyDisjointWith _ _).mp bc
      exact (h.relations.propertyDisjointWith _ _).mpr
        ⟨ha,hc,fun x y hx => apart x y (inc x y hx)⟩⟩,
    ⟨[disjointProp a b, ⟨c,a,d⟩, ⟨c,b,e⟩], different d e, by
      intro i p h ρ ab left right
      have apart := ((h.relations.propertyDisjointWith _ _).mp ab).2.2
      exact (h.relations.differentFrom (ρ 3) (ρ 4)).mpr fun eq =>
        apart (ρ 2) (ρ 4) ((congrArg (i.iext (ρ 0) (ρ 2)) eq).mp left) right⟩,
    ⟨[disjointProp a b, ⟨c,a,e⟩, ⟨d,b,e⟩], different c d, by
      intro i p h ρ ab left right
      have apart := ((h.relations.propertyDisjointWith _ _).mp ab).2.2
      exact (h.relations.differentFrom (ρ 2) (ρ 3)).mpr fun eq =>
        apart (ρ 3) (ρ 4) ((congrArg (fun x => i.iext (ρ 0) x (ρ 4)) eq).mp left) right⟩ ]

/-- Each entry carries its own proof, including direct forms for the
alternative typings of classes and properties. -/
def relationLaws : List Law :=
  identityLaws ++ classLaws ++ equivalentClassLaws ++
  classBounds RDFS.rdfsClass (fun _ _ hx => hx) ++
  classBounds owlClass (fun h x => (h.vocabulary.classes.cls.2 x).mp) ++
  propertyRelationLaws ++ equivalentPropertyLaws ++
  propertyBounds RDFS.rdfProperty (fun _ _ hx => hx) ++
  propertyBounds owlObjectProperty (fun h x => (h.vocabulary.classes.objectProperty.2 x).mp) ++
  propertyBounds owlDatatypeProperty (fun h x hx => (h.vocabulary.parts.dataProperty x hx).1) ++
  domainRangeLaws ++ disjointClassLaws ++ disjointPropertyLaws

#print axioms relationLaws
end L4Factoidal.OWL.RdfBased.ResourceLaw
