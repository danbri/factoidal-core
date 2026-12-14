/-
OWL 2 Mapping to RDF Graphs, second edition, §3.2.5, Table 16.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

The 39 rows that use a single triple. Table 16 conditions are on the
assignments after expression parsing. Whether the triple is still
present, whether to use Table 17, and the order of axiom extraction
are separate questions. The relation permits all matching bodies.
-/
import L4Factoidal.OWL.MappingDeclarations
import L4Factoidal.OWL.MappingAxiomAnnotations
import L4Factoidal.OWL.MappingAnnotationProperties

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

def owlDisjointWith : WfIri := ⟨"http://www.w3.org/2002/07/owl#disjointWith", rfl⟩
def owlEquivalentProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#equivalentProperty", rfl⟩
def owlPropertyDisjointWith : WfIri := ⟨"http://www.w3.org/2002/07/owl#propertyDisjointWith", rfl⟩
def owlReflexiveProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#ReflexiveProperty", rfl⟩
def owlIrreflexiveProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#IrreflexiveProperty", rfl⟩
def owlAsymmetricProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#AsymmetricProperty", rfl⟩

namespace Axioms

def characteristicType : ObjPropChar → WfIri
  | .functional => owlFunctionalProperty
  | .inverseFunctional => owlInverseFunctionalProperty
  | .reflexive => owlReflexiveProperty
  | .irreflexive => owlIrreflexiveProperty
  | .symmetric => owlSymmetricProperty
  | .asymmetric => owlAsymmetricProperty
  | .transitive => owlTransitiveProperty

/-- In §1, x and y range over IRIs or blank nodes, *:x over IRIs
and lt over literals. Subject.toTerm preserves both kinds of nodes.
As in Table 10 we exclude RDF 1.2 direction-bearing literals. Literal
lexical validity and the legality of entity IRIs are checked separately. -/
inductive Binary (a : Assignments) : Occurrence → Prop where
  -- All six declaration kinds, with the same types as in Table 7.
  | declaration (k : EntityKind) (i : WfIri) :
      Binary a ⟨typeTriple (.iri i) (declarationType k), .declaration [] k i⟩
  -- Class inclusions, equivalence and disjointness.
  | subClassOf {x y c d} (hx : a.CE x = some c) (hy : a.CE y = some d) :
      Binary a ⟨⟨x, rdfsSubClassOf, y.toTerm⟩, .subClassOf [] c d⟩
  | equivalentClasses {x y c d} (hx : a.CE x = some c) (hy : a.CE y = some d) :
      Binary a ⟨⟨x, owlEquivalentClass, y.toTerm⟩, .equivalentClasses [] [c, d]⟩
  | disjointClasses {x y c d} (hx : a.CE x = some c) (hy : a.CE y = some d) :
      Binary a ⟨⟨x, owlDisjointWith, y.toTerm⟩, .disjointClasses [] [c, d]⟩
  -- Object properties, including previously assigned inverse expressions.
  | subObjectPropertyOf {x y p q} (hx : a.OPE x = some p) (hy : a.OPE y = some q) :
      Binary a ⟨⟨x, rdfsSubPropertyOf, y.toTerm⟩, .subObjectPropertyOf [] (.single p) q⟩
  | equivalentObjectProperties {x y p q} (hx : a.OPE x = some p) (hy : a.OPE y = some q) :
      Binary a ⟨⟨x, owlEquivalentProperty, y.toTerm⟩, .equivalentObjectProperties [] [p, q]⟩
  | disjointObjectProperties {x y p q} (hx : a.OPE x = some p) (hy : a.OPE y = some q) :
      Binary a ⟨⟨x, owlPropertyDisjointWith, y.toTerm⟩, .disjointObjectProperties [] [p, q]⟩
  | objectPropertyDomain {x y p c} (hx : a.OPE x = some p) (hy : a.CE y = some c) :
      Binary a ⟨⟨x, rdfsDomain, y.toTerm⟩, .objectPropertyDomain [] p c⟩
  | objectPropertyRange {x y p c} (hx : a.OPE x = some p) (hy : a.CE y = some c) :
      Binary a ⟨⟨x, rdfsRange, y.toTerm⟩, .objectPropertyRange [] p c⟩
  | inverseObjectProperties {x y p q} (hx : a.OPE x = some p) (hy : a.OPE y = some q) :
      Binary a ⟨⟨x, owlInverseOf, y.toTerm⟩, .inverseObjectProperties [] p q⟩
  | characteristic (ch : ObjPropChar) {x p} (hx : a.OPE x = some p) :
      Binary a ⟨typeTriple x (characteristicType ch), .objectPropertyCharacteristic [] ch p⟩
  -- Data properties use CE at domains and DR at ranges.
  | subDataPropertyOf {x y p q} (hx : a.DPE x = some p) (hy : a.DPE y = some q) :
      Binary a ⟨⟨x, rdfsSubPropertyOf, y.toTerm⟩, .subDataPropertyOf [] p q⟩
  | equivalentDataProperties {x y p q} (hx : a.DPE x = some p) (hy : a.DPE y = some q) :
      Binary a ⟨⟨x, owlEquivalentProperty, y.toTerm⟩, .equivalentDataProperties [] [p, q]⟩
  | disjointDataProperties {x y p q} (hx : a.DPE x = some p) (hy : a.DPE y = some q) :
      Binary a ⟨⟨x, owlPropertyDisjointWith, y.toTerm⟩, .disjointDataProperties [] [p, q]⟩
  | dataPropertyDomain {x y p c} (hx : a.DPE x = some p) (hy : a.CE y = some c) :
      Binary a ⟨⟨x, rdfsDomain, y.toTerm⟩, .dataPropertyDomain [] p c⟩
  | dataPropertyRange {x y p d} (hx : a.DPE x = some p) (hy : a.DR y = some d) :
      Binary a ⟨⟨x, rdfsRange, y.toTerm⟩, .dataPropertyRange [] p d⟩
  | functionalDataProperty {x p} (hx : a.DPE x = some p) :
      Binary a ⟨typeTriple x owlFunctionalProperty, .functionalDataProperty [] p⟩
  -- Only an IRI can introduce a datatype definition.
  | datatypeDefinition {x y dt d} (hx : a.DR (.iri x) = some (.datatype dt))
      (hy : a.DR y = some d) :
      Binary a ⟨⟨.iri x, owlEquivalentClass, y.toTerm⟩, .datatypeDefinition [] dt d⟩
  -- Individual names need no declaration. Property assertion
  -- predicates are IRIs, even when the individuals are anonymous.
  | sameIndividual (x y : Subject) :
      Binary a ⟨⟨x, owlSameAs, y.toTerm⟩, .sameIndividual [] [ANN.individual x, ANN.individual y]⟩
  | differentIndividuals (x y : Subject) :
      Binary a ⟨⟨x, owlDifferentFrom, y.toTerm⟩,
        .differentIndividuals [] [ANN.individual x, ANN.individual y]⟩
  | classAssertion (x : Subject) {y c} (hy : a.CE y = some c) :
      Binary a ⟨⟨x, rdfType, y.toTerm⟩, .classAssertion [] c (ANN.individual x)⟩
  | objectPropertyAssertion (x z : Subject) {y p} (hy : a.OPE (.iri y) = some p) :
      Binary a ⟨⟨x, y, z.toTerm⟩, .objectPropertyAssertion [] p (ANN.individual x) (ANN.individual z)⟩
  | dataPropertyAssertion (x : Subject) {y p} (l : WfLiteral) (hy : a.DPE (.iri y) = some p)
      (hl : l.val.direction = none) :
      Binary a ⟨⟨x, y, .literal l⟩, .dataPropertyAssertion [] p (ANN.individual x) l⟩
  -- The final five rows. Table 9 assigns each AP IRI to itself.
  | annotationProperty {t body}
      (h : AnnotationPropertyAxiom (fun i => a.AP (.iri i) = some i) t body) :
      Binary a ⟨t, body⟩

variable {a b : Assignments} {r : Occurrence}

theorem Binary.unannotated (h : Binary a r) : annotations r.body = [] := by
  cases h <;> try rfl
  case annotationProperty h => cases h <;> rfl

/-- Filling a previously undefined slot cannot invalidate a match.
No previously assigned expression may be redefined (§3.2.1). -/
theorem Binary.mono (h : Binary a r) (e : b.extendsMap a) : Binary b r := by
  obtain ⟨ce, dr, op, dp, ap⟩ := e
  cases h with
  | declaration => exact .declaration _ _
  | subClassOf x y => exact .subClassOf (ce _ _ x) (ce _ _ y)
  | equivalentClasses x y => exact .equivalentClasses (ce _ _ x) (ce _ _ y)
  | disjointClasses x y => exact .disjointClasses (ce _ _ x) (ce _ _ y)
  | subObjectPropertyOf x y => exact .subObjectPropertyOf (op _ _ x) (op _ _ y)
  | equivalentObjectProperties x y => exact .equivalentObjectProperties (op _ _ x) (op _ _ y)
  | disjointObjectProperties x y => exact .disjointObjectProperties (op _ _ x) (op _ _ y)
  | objectPropertyDomain x y => exact .objectPropertyDomain (op _ _ x) (ce _ _ y)
  | objectPropertyRange x y => exact .objectPropertyRange (op _ _ x) (ce _ _ y)
  | inverseObjectProperties x y => exact .inverseObjectProperties (op _ _ x) (op _ _ y)
  | characteristic ch x => exact .characteristic ch (op _ _ x)
  | subDataPropertyOf x y => exact .subDataPropertyOf (dp _ _ x) (dp _ _ y)
  | equivalentDataProperties x y => exact .equivalentDataProperties (dp _ _ x) (dp _ _ y)
  | disjointDataProperties x y => exact .disjointDataProperties (dp _ _ x) (dp _ _ y)
  | dataPropertyDomain x y => exact .dataPropertyDomain (dp _ _ x) (ce _ _ y)
  | dataPropertyRange x y => exact .dataPropertyRange (dp _ _ x) (dr _ _ y)
  | functionalDataProperty x => exact .functionalDataProperty (dp _ _ x)
  | datatypeDefinition x y => exact .datatypeDefinition (dr _ _ x) (dr _ _ y)
  | sameIndividual => exact .sameIndividual _ _
  | differentIndividuals => exact .differentIndividuals _ _
  | classAssertion x y => exact .classAssertion x (ce _ _ y)
  | objectPropertyAssertion x z y => exact .objectPropertyAssertion x z (op _ _ y)
  | dataPropertyAssertion x l y hl => exact .dataPropertyAssertion x l (dp _ _ y) hl
  | annotationProperty h =>
    apply Binary.annotationProperty
    cases h with
    | deprecatedClass => exact .deprecatedClass _
    | deprecatedProperty => exact .deprecatedProperty _
    | subProperty x y => exact .subProperty (ap _ _ x) (ap _ _ y)
    | domain x => exact .domain (ap _ _ x)
    | range x => exact .range (ap _ _ x)

private theorem node_ne_literal (x : Subject) (l : WfLiteral) : x.toTerm ≠ .literal l := by
  cases x <;> simp [Subject.toTerm]

/-- Among these rows only the data property assertion can take a
literal object. Annotation triples were handled earlier in Table 10. -/
theorem literal_iff (a : Assignments) (x : Subject) (p : WfIri) (l : WfLiteral) (body : Axiom) :
    Binary a ⟨⟨x,p,.literal l⟩, body⟩ ↔ l.val.direction = none ∧
      ∃ q, a.DPE (.iri p) = some q ∧ body = .dataPropertyAssertion [] q (ANN.individual x) l := by
  constructor
  · intro h
    generalize e : (⟨⟨x,p,.literal l⟩, body⟩ : Occurrence) = r at h
    cases h <;> simp only [Occurrence.mk.injEq, typeTriple, Triple.mk.injEq,
      reduceCtorEq, and_false, false_and, Ne.symm (node_ne_literal _ _)] at e
    case annotationProperty ha => cases ha <;> simp [deprecatedAxiom] at e
    case dataPropertyAssertion ht hl => grind
  · rintro ⟨hl, q, hq, rfl⟩
    exact .dataPropertyAssertion x l hq hl

#print axioms Binary.unannotated
#print axioms Binary.mono
#print axioms literal_iff

end Axioms
end L4Factoidal.OWL.Mapping
