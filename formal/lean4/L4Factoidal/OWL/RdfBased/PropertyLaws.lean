/-
Positive rule instances of OWL 2 RDF-Based Semantics (2012),
Tables 5.4, 5.6, 5.12 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Each proof is for arbitrary resources. A variable in predicate
position denotes the same resource at its other occurrences.
Neither distinct names nor unique descriptions of restrictions
are assumed.
-/
import L4Factoidal.OWL.RdfBased.ResourceLaw

namespace L4Factoidal.OWL.RdfBased.ResourceLaw
open L4Factoidal.RDF RL

private abbrev onProp (r q : Symbol) : Atom := ⟨r,.iri owlOnProperty,q⟩
private abbrev someV (r t : Symbol) : Atom := ⟨r,.iri owlSomeValuesFrom,t⟩
private abbrev allV (r t : Symbol) : Atom := ⟨r,.iri owlAllValuesFrom,t⟩
private abbrev hasV (r x : Symbol) : Atom := ⟨r,.iri owlHasValue,x⟩
private abbrev selfV (r x : Symbol) : Atom := ⟨r,.iri owlHasSelf,x⟩
private abbrev isa (x t : Symbol) : Atom := ⟨x,.iri rdfType,t⟩
private abbrev sc (x y : Symbol) : Atom := ⟨x,.iri rdfsSubClassOf,y⟩
private abbrev sp (x y : Symbol) : Atom := ⟨x,.iri rdfsSubPropertyOf,y⟩
private abbrev inv (x y : Symbol) : Atom := ⟨x,.iri owlInverseOf,y⟩
private abbrev comp (x y : Symbol) : Atom := ⟨x,.iri owlComplementOf,y⟩

/-! ## Table 5.6. Membership -/

private def membership : List Law :=
  [ ⟨[allV a b,onProp a c,isa d a,⟨d,c,e⟩],isa e b,by
      intro i p h ρ all onP mem edge
      exact (h.restrictions.allValues _ _ _ all onP _).mp mem _ edge⟩,
    ⟨[allV a b,onProp a c,sc f a,isa d f,⟨d,c,e⟩],isa e b,by
      intro i p h ρ all onP sub mem edge
      have inside := ((h.relations.subClassOf _ _).mp sub).2.2 _ mem
      exact (h.restrictions.allValues _ _ _ all onP _).mp inside _ edge⟩,
    ⟨[someV a b,onProp a c,⟨d,c,e⟩,isa e b],isa d a,by
      intro i p h ρ someV' onP edge mem
      exact (h.restrictions.someValues _ _ _ someV' onP _).mpr ⟨ρ 4,edge,mem⟩⟩,
    ⟨[someV a (.iri owlThing),onProp a c,⟨d,c,e⟩],isa d a,by
      intro i p h ρ someV' onP edge
      exact (h.restrictions.someValues _ _ _ someV' onP _).mpr
        ⟨ρ 4,edge,h.vocabulary.classes.thing.2 _⟩⟩,
    ⟨[hasV a b,onProp a c,isa d a],⟨d,c,b⟩,by
      intro i p h ρ hv onP mem
      exact (h.restrictions.hasValue _ _ _ hv onP _).mp mem⟩,
    ⟨[hasV a b,onProp a c,⟨d,c,b⟩],isa d a,by
      intro i p h ρ hv onP edge
      exact (h.restrictions.hasValue _ _ _ hv onP _).mpr edge⟩,
    -- The trigger in Table 5.6 does not depend on the object of owl:hasSelf.
    ⟨[selfV a b,onProp a c,isa d a],⟨d,c,d⟩,by
      intro i p h ρ self onP mem
      exact (h.restrictions.hasSelf _ _ _ self onP _).mp mem⟩,
    ⟨[selfV a b,onProp a c,⟨d,c,d⟩],isa d a,by
      intro i p h ρ self onP edge
      exact (h.restrictions.hasSelf _ _ _ self onP _).mpr edge⟩ ]

/-! ## Restriction comparison by extension inclusion -/

private theorem restricted {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {r q : i.idom} (onP : i.iext (i.iIri owlOnProperty) r q) :
    icext i r (i.iIri RDFS.rdfsClass) :=
  h.vocabulary.classes.restriction.2 r (h.vocabulary.properties.onProperty.2 r q onP).1

private theorem compareRestrictions {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {r s q t : i.idom} (l : i.iext (i.iIri owlOnProperty) r q)
    (u : i.iext (i.iIri owlOnProperty) s t)
    (incl : ∀ x, icext i x r → icext i x s) : i.iext (i.iIri rdfsSubClassOf) r s :=
  (h.relations.subClassOf r s).mpr ⟨restricted h l,restricted h u,incl⟩

-- Both quantifiers are covariant in the filler. In the property,
-- existential restrictions are covariant and universal ones contravariant.
private def comparisons : List Law :=
  [ ⟨[someV a c,someV b d,sc c d,onProp a e,onProp b e],sc a b,by
      intro i p h ρ l r sub left right
      apply compareRestrictions h left right
      intro x mem
      obtain ⟨y,edge,ty⟩ := (h.restrictions.someValues _ _ _ l left x).mp mem
      exact (h.restrictions.someValues _ _ _ r right x).mpr
        ⟨y,edge,((h.relations.subClassOf _ _).mp sub).2.2 y ty⟩⟩,
    ⟨[allV a c,allV b d,sc c d,onProp a e,onProp b e],sc a b,by
      intro i p h ρ l r sub left right
      apply compareRestrictions h left right
      intro x mem
      apply (h.restrictions.allValues _ _ _ r right x).mpr
      exact fun y edge => ((h.relations.subClassOf _ _).mp sub).2.2 y
        ((h.restrictions.allValues _ _ _ l left x).mp mem y edge)⟩,
    ⟨[someV a c,someV b c,onProp a d,onProp b e,sp d e],sc a b,by
      intro i p h ρ l r left right sub
      apply compareRestrictions h left right
      intro x mem
      obtain ⟨y,edge,ty⟩ := (h.restrictions.someValues _ _ _ l left x).mp mem
      exact (h.restrictions.someValues _ _ _ r right x).mpr
        ⟨y,((h.relations.subPropertyOf _ _).mp sub).2.2 x y edge,ty⟩⟩,
    ⟨[allV a c,allV b c,onProp a d,onProp b e,sp e d],sc a b,by
      intro i p h ρ l r left right sub
      apply compareRestrictions h left right
      intro x mem
      apply (h.restrictions.allValues _ _ _ r right x).mpr
      exact fun y edge => (h.restrictions.allValues _ _ _ l left x).mp mem y
        (((h.relations.subPropertyOf _ _).mp sub).2.2 x y edge)⟩,
    ⟨[hasV a c,hasV b c,onProp a d,onProp b e,sp d e],sc a b,by
      intro i p h ρ l r left right sub
      apply compareRestrictions h left right
      intro x mem
      exact (h.restrictions.hasValue _ _ _ r right x).mpr
        (((h.relations.subPropertyOf _ _).mp sub).2.2 x _
          ((h.restrictions.hasValue _ _ _ l left x).mp mem))⟩,
    ⟨[selfV a c,selfV b f,onProp a d,onProp b e,sp d e],sc a b,by
      intro i p h ρ l r left right sub
      apply compareRestrictions h left right
      intro x mem
      exact (h.restrictions.hasSelf _ _ _ r right x).mpr
        (((h.relations.subPropertyOf _ _).mp sub).2.2 x x
          ((h.restrictions.hasSelf _ _ _ l left x).mp mem))⟩,
    ⟨[someV a c,allV b c,onProp a d,onProp b d,isa d (.iri owlFunctionalProperty)],sc a b,by
      intro i p h ρ l r left right unique
      apply compareRestrictions h left right
      intro x mem
      obtain ⟨y,edge,ty⟩ := (h.restrictions.someValues _ _ _ l left x).mp mem
      apply (h.restrictions.allValues _ _ _ r right x).mpr
      intro z other
      exact (h.properties.condFunctional _ x y z unique edge other) ▸ ty⟩ ]

/-! ## Domain and range consequences of restrictions -/

private def bounds : List Law :=
  [ ⟨[allV a b,onProp a c,sc (.iri owlThing) a],⟨c,.iri rdfsRange,b⟩,by
      intro i p h ρ all onP sub
      apply (h.relations.range _ _).mpr
      refine ⟨(h.vocabulary.properties.onProperty.2 _ _ onP).2,
        (h.vocabulary.properties.allValuesFrom.2 _ _ all).2,?_⟩
      intro x y edge
      have mem := ((h.relations.subClassOf _ _).mp sub).2.2 x (h.vocabulary.classes.thing.2 x)
      exact (h.restrictions.allValues _ _ _ all onP x).mp mem y edge⟩,
    ⟨[someV a (.iri owlThing),onProp a c,sc a b],⟨c,.iri rdfsDomain,b⟩,by
      intro i p h ρ someV' onP sub
      obtain ⟨_,cls,incl⟩ := (h.relations.subClassOf _ _).mp sub
      apply (h.relations.domain _ _).mpr
      refine ⟨(h.vocabulary.properties.onProperty.2 _ _ onP).2,cls,?_⟩
      intro x y edge
      exact incl x ((h.restrictions.someValues _ _ _ someV' onP x).mpr
        ⟨y,edge,h.vocabulary.classes.thing.2 y⟩)⟩,
    ⟨[allV a b,onProp a c,⟨c,.iri rdfsRange,b⟩],sc (.iri owlThing) a,by
      intro i p h ρ all onP rng
      apply (h.relations.subClassOf _ _).mpr
      exact ⟨h.vocabulary.classes.thing.1,restricted h onP,fun x _ =>
        (h.restrictions.allValues _ _ _ all onP x).mpr
          (fun y => h.relations.condRange _ _ x y rng)⟩⟩,
    ⟨[someV a b,onProp a c,⟨c,.iri rdfsDomain,d⟩],sc a d,by
      intro i p h ρ someV' onP dom
      obtain ⟨_,cls,incl⟩ := (h.relations.domain _ _).mp dom
      apply (h.relations.subClassOf _ _).mpr
      refine ⟨restricted h onP,cls,?_⟩
      intro x mem
      obtain ⟨y,edge,_⟩ := (h.restrictions.someValues _ _ _ someV' onP x).mp mem
      exact incl x y edge⟩,
    ⟨[allV a b,onProp a c,isa c (.iri owlReflexiveProperty)],sc a b,by
      intro i p h ρ all onP refl
      apply (h.relations.subClassOf _ _).mpr
      exact ⟨restricted h onP,(h.vocabulary.properties.allValuesFrom.2 _ _ all).2,fun x mem =>
        (h.restrictions.allValues _ _ _ all onP x).mp mem x
          (((h.properties.reflexive _).mp refl).2 x)⟩⟩,
    ⟨[someV a b,onProp a c,isa c (.iri owlReflexiveProperty)],sc b a,by
      intro i p h ρ someV' onP refl
      apply (h.relations.subClassOf _ _).mpr
      exact ⟨(h.vocabulary.properties.someValuesFrom.2 _ _ someV').2,restricted h onP,fun x mem =>
        (h.restrictions.someValues _ _ _ someV' onP x).mpr
          ⟨x,((h.properties.reflexive _).mp refl).2 x,mem⟩⟩⟩ ]

/-! ## Table 5.12. Inverse properties -/

private def inverses : List Law :=
  [ ⟨[inv a b],inv b a,by
      intro i p h ρ inverse
      exact h.properties.condInverseOfSymmetric _ _ inverse⟩,
    ⟨[inv a b,⟨c,a,d⟩],⟨d,b,c⟩,by
      intro i p h ρ inverse edge
      exact (h.properties.condInverseOf _ _ _ _ inverse).mp edge⟩,
    ⟨[inv a b,⟨d,b,c⟩],⟨c,a,d⟩,by
      intro i p h ρ inverse edge
      exact (h.properties.condInverseOf _ _ _ _ inverse).mpr edge⟩,
    ⟨[inv a b,isa a (.iri owlFunctionalProperty)],isa b (.iri owlInverseFunctionalProperty),by
      intro i p h ρ inverse unique
      exact (h.properties.inverse_functional_iff inverse).mp unique⟩,
    ⟨[inv a b,isa a (.iri owlInverseFunctionalProperty)],isa b (.iri owlFunctionalProperty),by
      intro i p h ρ inverse unique
      exact (h.properties.inverse_functional_iff
        (h.properties.condInverseOfSymmetric _ _ inverse)).mpr unique⟩,
    ⟨[inv a b,inv a c],⟨b,.iri owlEquivalentProperty,c⟩,by
      intro i p h ρ ab ac
      obtain ⟨_,pb,revB⟩ := (h.properties.inverse _ _).mp ab
      obtain ⟨_,pc,revC⟩ := (h.properties.inverse _ _).mp ac
      exact (h.relations.equivalentProperty _ _).mpr
        ⟨pb,pc,fun x y => (revB y x).symm.trans (revC y x)⟩⟩,
    ⟨[inv a b,⟨a,.iri rdfsDomain,c⟩],⟨b,.iri rdfsRange,c⟩,by
      intro i p h ρ inverse dom
      obtain ⟨_,pb,rev⟩ := (h.properties.inverse _ _).mp inverse
      obtain ⟨_,cls,incl⟩ := (h.relations.domain _ _).mp dom
      exact (h.relations.range _ _).mpr
        ⟨pb,cls,fun x y edge => incl y x ((rev y x).mpr edge)⟩⟩,
    ⟨[inv a b,⟨a,.iri rdfsRange,c⟩],⟨b,.iri rdfsDomain,c⟩,by
      intro i p h ρ inverse rng
      obtain ⟨_,pb,rev⟩ := (h.properties.inverse _ _).mp inverse
      obtain ⟨_,cls,incl⟩ := (h.relations.range _ _).mp rng
      exact (h.relations.domain _ _).mpr
        ⟨pb,cls,fun x y edge => incl y x ((rev y x).mpr edge)⟩⟩,
    ⟨[inv a a],isa a (.iri owlSymmetricProperty),by
      intro i p h ρ inverse
      obtain ⟨prop,_,rev⟩ := (h.properties.inverse _ _).mp inverse
      exact (h.properties.symmetric _).mpr ⟨prop,fun x y => (rev x y).mp⟩⟩,
    ⟨[isa a (.iri owlSymmetricProperty)],inv a a,by
      intro i p h ρ sym
      obtain ⟨prop,rev⟩ := (h.properties.symmetric _).mp sym
      exact (h.properties.inverse _ _).mpr ⟨prop,prop,fun x y => ⟨rev x y,rev y x⟩⟩⟩ ]

/-! ## Table 5.13. Property characteristics -/

private def characteristics : List Law :=
  [ ⟨[isa a (.iri owlSymmetricProperty),⟨b,a,c⟩],⟨c,a,b⟩,by
      intro i p h ρ sym edge
      exact h.properties.condSymmetric _ _ _ sym edge⟩,
    ⟨[isa a (.iri owlTransitiveProperty),⟨b,a,c⟩,⟨c,a,d⟩],⟨b,a,d⟩,by
      intro i p h ρ trans left right
      exact h.properties.condTransitive _ _ _ _ trans left right⟩,
    ⟨[isa a (.iri owlFunctionalProperty),⟨b,a,c⟩,⟨b,a,d⟩],⟨c,.iri owlSameAs,d⟩,by
      intro i p h ρ unique left right
      exact (h.relations.sameAs _ _).mpr (h.properties.condFunctional _ _ _ _ unique left right)⟩,
    ⟨[isa a (.iri owlInverseFunctionalProperty),⟨b,a,d⟩,⟨c,a,d⟩],⟨b,.iri owlSameAs,c⟩,by
      intro i p h ρ unique left right
      exact (h.relations.sameAs _ _).mpr
        (((h.properties.inverseFunctional _).mp unique).2 _ _ _ left right)⟩,
    ⟨[isa a (.iri owlReflexiveProperty)],⟨b,a,b⟩,by
      intro i p h ρ refl
      exact ((h.properties.reflexive _).mp refl).2 _⟩,
    ⟨[isa a (.iri owlIrreflexiveProperty),⟨b,a,c⟩],⟨b,.iri owlDifferentFrom,c⟩,by
      intro i p h ρ irr edge
      apply (h.relations.differentFrom (ρ 1) (ρ 2)).mpr
      intro eq
      have pair : i.iext (ρ 0) (ρ 1) (ρ 2) := edge
      rw [eq] at pair
      exact ((h.properties.irreflexive _).mp irr).2 _ pair⟩,
    ⟨[isa a (.iri owlAsymmetricProperty)],isa a (.iri owlIrreflexiveProperty),by
      intro i p h ρ asymm
      obtain ⟨prop,apart⟩ := (h.properties.asymmetric _).mp asymm
      exact (h.properties.irreflexive _).mpr ⟨prop,fun x edge => apart x x edge edge⟩⟩,
    ⟨[inv a b,isa a (.iri owlAsymmetricProperty)],⟨a,.iri owlPropertyDisjointWith,b⟩,by
      intro i p h ρ inverse asymm
      obtain ⟨pa,pb,rev⟩ := (h.properties.inverse _ _).mp inverse
      exact (h.relations.propertyDisjointWith _ _).mpr ⟨pa,pb,fun x y left right =>
        ((h.properties.asymmetric _).mp asymm).2 x y left ((rev y x).mpr right)⟩⟩,
    ⟨[isa a (.iri owlSymmetricProperty),isa a (.iri owlFunctionalProperty)],
      isa a (.iri owlInverseFunctionalProperty),by
      intro i p h ρ sym unique
      obtain ⟨prop,rev⟩ := (h.properties.symmetric _).mp sym
      exact (h.properties.inverseFunctional _).mpr ⟨prop,fun x y z u v =>
        h.properties.condFunctional _ z x y unique (rev x z u) (rev y z v)⟩⟩,
    ⟨[isa a (.iri owlSymmetricProperty),isa a (.iri owlInverseFunctionalProperty)],
      isa a (.iri owlFunctionalProperty),by
      intro i p h ρ sym unique
      obtain ⟨prop,rev⟩ := (h.properties.symmetric _).mp sym
      exact (h.properties.functional _).mpr ⟨prop,fun x y z u v =>
        ((h.properties.inverseFunctional _).mp unique).2 y z x (rev x y u) (rev x z v)⟩⟩ ]

-- Functionality, inverse functionality, irreflexivity and asymmetry
-- descend to subproperties. Reflexivity goes in the other direction.
private def inherited : List Law :=
  [ ⟨[sp a b,isa b (.iri owlFunctionalProperty)],isa a (.iri owlFunctionalProperty),by
      intro i p h ρ sub unique
      obtain ⟨pa,_,incl⟩ := (h.relations.subPropertyOf _ _).mp sub
      exact (h.properties.functional _).mpr ⟨pa,fun x y z u v =>
        h.properties.condFunctional _ x y z unique (incl x y u) (incl x z v)⟩⟩,
    ⟨[sp a b,isa b (.iri owlInverseFunctionalProperty)],isa a (.iri owlInverseFunctionalProperty),by
      intro i p h ρ sub unique
      obtain ⟨pa,_,incl⟩ := (h.relations.subPropertyOf _ _).mp sub
      exact (h.properties.inverseFunctional _).mpr ⟨pa,fun x y z u v =>
        ((h.properties.inverseFunctional _).mp unique).2 x y z (incl x z u) (incl y z v)⟩⟩,
    ⟨[sp a b,isa b (.iri owlIrreflexiveProperty)],isa a (.iri owlIrreflexiveProperty),by
      intro i p h ρ sub irr
      obtain ⟨pa,_,incl⟩ := (h.relations.subPropertyOf _ _).mp sub
      exact (h.properties.irreflexive _).mpr ⟨pa,fun x edge =>
        ((h.properties.irreflexive _).mp irr).2 x (incl x x edge)⟩⟩,
    ⟨[sp a b,isa b (.iri owlAsymmetricProperty)],isa a (.iri owlAsymmetricProperty),by
      intro i p h ρ sub asymm
      obtain ⟨pa,_,incl⟩ := (h.relations.subPropertyOf _ _).mp sub
      exact (h.properties.asymmetric _).mpr ⟨pa,fun x y u v =>
        ((h.properties.asymmetric _).mp asymm).2 x y (incl x y u) (incl y x v)⟩⟩,
    ⟨[sp a b,isa a (.iri owlReflexiveProperty)],isa b (.iri owlReflexiveProperty),by
      intro i p h ρ sub refl
      obtain ⟨_,pb,incl⟩ := (h.relations.subPropertyOf _ _).mp sub
      exact (h.properties.reflexive _).mpr ⟨pb,fun x =>
        incl x x (((h.properties.reflexive _).mp refl).2 x)⟩⟩ ]

/-! ## Table 5.4. Class complements -/

private theorem commonComplement {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {x y z : i.idom} (l : i.iext (i.iIri owlComplementOf) x z)
    (r : i.iext (i.iIri owlComplementOf) y z) :
    i.iext (i.iIri owlEquivalentClass) x y := by
  obtain ⟨cx,_,left⟩ := (h.boolean.complementOf _ _).mp l
  obtain ⟨cy,_,right⟩ := (h.boolean.complementOf _ _).mp r
  exact (h.relations.equivalentClass _ _).mpr
    ⟨cx,cy,fun u => (left u).trans (right u).symm⟩

private def complements : List Law :=
  [ ⟨[comp a b],comp b a,by
      intro i p h ρ edge
      exact h.boolean.condComplementOfSymmetric _ _ edge⟩,
    ⟨[comp a b],⟨a,.iri owlDisjointWith,b⟩,by
      intro i p h ρ edge
      exact (h.complement_condition _ _ edge).1⟩,
    ⟨[comp a b],⟨b,.iri owlDisjointWith,a⟩,by
      intro i p h ρ edge
      exact (h.complement_condition _ _ edge).2⟩,
    ⟨[comp a b,comp c b],⟨a,.iri owlEquivalentClass,c⟩,by
      intro i p h ρ left right
      exact commonComplement h left right⟩,
    ⟨[comp a b,comp b c],⟨a,.iri owlEquivalentClass,c⟩,by
      intro i p h ρ left right
      exact commonComplement h left (h.boolean.condComplementOfSymmetric _ _ right)⟩,
    ⟨[comp a b,⟨c,.iri owlDisjointWith,b⟩],sc c a,by
      intro i p h ρ edge disjoint
      obtain ⟨ca,_,complement⟩ := (h.boolean.complementOf _ _).mp edge
      obtain ⟨cc,_,apart⟩ := (h.relations.disjointWith _ _).mp disjoint
      exact (h.relations.subClassOf _ _).mpr ⟨cc,ca,fun x mem =>
        (complement x).mpr (apart x mem)⟩⟩,
    ⟨[comp a b,comp c d,sc b d],sc c a,by
      intro i p h ρ left right sub
      obtain ⟨ca,_,ab⟩ := (h.boolean.complementOf _ _).mp left
      obtain ⟨cc,_,cd⟩ := (h.boolean.complementOf _ _).mp right
      have incl := ((h.relations.subClassOf _ _).mp sub).2.2
      exact (h.relations.subClassOf _ _).mpr
        ⟨cc,ca,fun x mem => (ab x).mpr fun hit => (cd x).mp mem (incl x hit)⟩⟩,
    -- The existential and universal restrictions on complementary
    -- fillers are themselves complementary, including for empty fibres.
    ⟨[someV a c,allV b d,comp c d,onProp a e,onProp b e],comp a b,by
      intro i p h ρ l r edge left right
      have apart := ((h.boolean.complementOf _ _).mp edge).2.2
      apply (h.boolean.complementOf _ _).mpr
      refine ⟨restricted h left,restricted h right,?_⟩
      intro x
      have ex := h.restrictions.someValues _ _ _ l left x
      have all := h.restrictions.allValues _ _ _ r right x
      constructor
      · intro yes no
        obtain ⟨y,xy,hy⟩ := ex.mp yes
        exact (apart y).mp hy (all.mp no y xy)
      · intro no
        apply Classical.byContradiction
        intro missing
        apply no
        apply all.mpr
        intro y xy
        exact Classical.byContradiction fun hy => missing (ex.mpr ⟨y,xy,(apart y).mpr hy⟩)⟩ ]

def propertyLaws : List Law :=
  membership ++ comparisons ++ bounds ++ inverses ++ characteristics ++ inherited ++ complements

#print axioms propertyLaws
end L4Factoidal.OWL.RdfBased.ResourceLaw
