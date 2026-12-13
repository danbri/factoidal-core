/-
OWL 2 Structural Specification, second edition (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

§§5–10. These are syntax trees. An operand sequence represents written
syntax, with its arity and positions. Equality of trees does not implement
§2.1 structural equivalence. For instance, argument order in a property
chain matters, whereas order within an intersection does not.
-/
import L4Factoidal.RDF.Terms

namespace L4Factoidal.OWL.Struct

open L4Factoidal.RDF

/-! ## Individuals, property expressions, data ranges -/

/-- Structural Specification section 5.6: a named individual is an
IRI; an anonymous individual is a node ID (`_:label`). -/
inductive Individual where
  | named (i : WfIri)
  | anon  (label : String)

/-- Section 6.1: an object property, or the inverse of one. -/
inductive ObjPropExpr where
  | prop    (p : WfIri)
  | inverse (p : WfIri)

/-- Section 7: data ranges. A datatype is an IRI. -/
inductive DataRange where
  | datatype     (dt : WfIri)
  | intersection (drs : List DataRange)
  | union        (drs : List DataRange)
  | complement   (dr : DataRange)
  | oneOf        (lits : List WfLiteral)
  /-- `DatatypeRestriction( DT F1 lt1 ... Fn ltn )`. -/
  | restriction  (dt : WfIri) (facets : List (WfIri × WfLiteral))

/-! ## Class expressions — section 8 -/

inductive ClassExpr where
  | cls          (c : WfIri)
  | intersection (ces : List ClassExpr)
  | union        (ces : List ClassExpr)
  | complement   (ce : ClassExpr)
  | oneOf        (inds : List Individual)
  | someValuesFrom (ope : ObjPropExpr) (ce : ClassExpr)
  | allValuesFrom  (ope : ObjPropExpr) (ce : ClassExpr)
  | hasValue       (ope : ObjPropExpr) (ind : Individual)
  | hasSelf        (ope : ObjPropExpr)
  /-- `ObjectMinCardinality( n OPE [CE] )`; `none` is the unqualified form. -/
  | minCard   (n : Nat) (ope : ObjPropExpr) (ce : Option ClassExpr)
  | maxCard   (n : Nat) (ope : ObjPropExpr) (ce : Option ClassExpr)
  | exactCard (n : Nat) (ope : ObjPropExpr) (ce : Option ClassExpr)
  /-- `DataSomeValuesFrom( DPE1 ... DPEn DR )`; n may exceed one. -/
  | dataSomeValuesFrom (dpes : List WfIri) (dr : DataRange)
  | dataAllValuesFrom  (dpes : List WfIri) (dr : DataRange)
  | dataHasValue       (dp : WfIri) (lit : WfLiteral)
  | dataMinCard   (n : Nat) (dp : WfIri) (dr : Option DataRange)
  | dataMaxCard   (n : Nat) (dp : WfIri) (dr : Option DataRange)
  | dataExactCard (n : Nat) (dp : WfIri) (dr : Option DataRange)

/-! ## Annotations — section 10 -/

/-- An annotation value: an IRI, an anonymous individual or a literal. -/
inductive AnnValue where
  | iri  (i : WfIri)
  | anon (label : String)
  | lit  (l : WfLiteral)

/-- `Annotation( annotationAnnotations AP av )`: the annotations OF the
annotation come first. -/
inductive Annotation where
  | mk (anns : List Annotation) (prop : WfIri) (value : AnnValue)

/-! ## Axioms — sections 9 and 10 -/

/-- The entity kinds a declaration introduces (section 5.8). -/
inductive EntityKind where
  | cls | datatype | objectProperty | dataProperty | annotationProperty
  | namedIndividual
deriving DecidableEq

/-- The seven characteristics of an object property (section 9.2). -/
inductive ObjPropChar where
  | functional | inverseFunctional | reflexive | irreflexive
  | symmetric | asymmetric | transitive
deriving DecidableEq

/-- The sub-property side of `SubObjectPropertyOf`. -/
inductive SubObjProp where
  | single (ope : ObjPropExpr)
  | chain  (opes : List ObjPropExpr)

/-- Every axiom carries the annotations written inside it (the
`axiomAnnotations` production). -/
inductive Axiom where
  | declaration (anns : List Annotation) (kind : EntityKind) (iri : WfIri)
  | subClassOf (anns : List Annotation) (sub sup : ClassExpr)
  | equivalentClasses (anns : List Annotation) (ces : List ClassExpr)
  | disjointClasses (anns : List Annotation) (ces : List ClassExpr)
  | disjointUnion (anns : List Annotation) (c : WfIri) (ces : List ClassExpr)
  | subObjectPropertyOf (anns : List Annotation) (sub : SubObjProp) (sup : ObjPropExpr)
  | equivalentObjectProperties (anns : List Annotation) (opes : List ObjPropExpr)
  | disjointObjectProperties (anns : List Annotation) (opes : List ObjPropExpr)
  | inverseObjectProperties (anns : List Annotation) (a b : ObjPropExpr)
  | objectPropertyDomain (anns : List Annotation) (ope : ObjPropExpr) (ce : ClassExpr)
  | objectPropertyRange (anns : List Annotation) (ope : ObjPropExpr) (ce : ClassExpr)
  | objectPropertyCharacteristic (anns : List Annotation) (ch : ObjPropChar)
      (ope : ObjPropExpr)
  | subDataPropertyOf (anns : List Annotation) (sub sup : WfIri)
  | equivalentDataProperties (anns : List Annotation) (dps : List WfIri)
  | disjointDataProperties (anns : List Annotation) (dps : List WfIri)
  | dataPropertyDomain (anns : List Annotation) (dp : WfIri) (ce : ClassExpr)
  | dataPropertyRange (anns : List Annotation) (dp : WfIri) (dr : DataRange)
  | functionalDataProperty (anns : List Annotation) (dp : WfIri)
  | datatypeDefinition (anns : List Annotation) (dt : WfIri) (dr : DataRange)
  | hasKey (anns : List Annotation) (ce : ClassExpr) (opes : List ObjPropExpr)
      (dps : List WfIri)
  | sameIndividual (anns : List Annotation) (inds : List Individual)
  | differentIndividuals (anns : List Annotation) (inds : List Individual)
  | classAssertion (anns : List Annotation) (ce : ClassExpr) (ind : Individual)
  | objectPropertyAssertion (anns : List Annotation) (ope : ObjPropExpr)
      (src tgt : Individual)
  | negativeObjectPropertyAssertion (anns : List Annotation) (ope : ObjPropExpr)
      (src tgt : Individual)
  | dataPropertyAssertion (anns : List Annotation) (dp : WfIri) (src : Individual)
      (lit : WfLiteral)
  | negativeDataPropertyAssertion (anns : List Annotation) (dp : WfIri)
      (src : Individual) (lit : WfLiteral)
  /-- The subject of an annotation assertion is an IRI or an anonymous
  individual (`AnnotationSubject`, section 10.2.1). -/
  | annotationAssertion (anns : List Annotation) (prop : WfIri)
      (subject : Individual) (value : AnnValue)
  | subAnnotationPropertyOf (anns : List Annotation) (sub sup : WfIri)
  | annotationPropertyDomain (anns : List Annotation) (prop : WfIri) (dom : WfIri)
  | annotationPropertyRange (anns : List Annotation) (prop : WfIri) (rng : WfIri)

/-! ## Ontologies and imports, §§3.1, 3.4–3.5 -/

/-- Top-level components are sets. Parameters allow axiom and annotation
identities modulo structural equivalence. With raw syntax trees the same
type describes just the sets of written trees. -/
structure OntologyDen (Ax Ann : Type) where
  iri : Option WfIri
  versionIri : Option WfIri
  imports : WfIri → Prop
  annotations : Ann → Prop
  axioms : Ax → Prop

def OntologyDen.validHeader {Ax Ann : Type} (o : OntologyDen Ax Ann) : Prop :=
  (∃ v, o.versionIri = some v) → ∃ i, o.iri = some i

namespace Imports
variable {Id Ax Ann : Type}

/-- Document IRIs are distinct from the ontologies they identify.
Resolution is a parameter of this relation. -/
def Directly (doc : Id → OntologyDen Ax Ann) (resolves : WfIri → Id → Prop)
    (o imported : Id) : Prop :=
  ∃ i, (doc o).imports i ∧ resolves i imported

/-- The import closure includes the root. Multiple paths and cycles
do not duplicate ontologies. -/
inductive Closure (edge : Id → Id → Prop) (root : Id) : Id → Prop where
  | self : Closure edge root root
  | step {o p} : Closure edge root o → edge o p → Closure edge root p

theorem least {edge : Id → Id → Prop} {root : Id} {S : Id → Prop}
    (base : S root) (closed : ∀ o p, S o → edge o p → S p) :
    ∀ o, Closure edge root o → S o := by
  intro o h
  induction h with
  | self => exact base
  | step _ e ih => exact closed _ _ ih e

/-- §3.4, §5.6.2. Axioms of different source ontologies must not
share an anonymous individual. The occurrence relation singles out
anonymous individuals only. Named entities may be shared freely. -/
def Apart {Anon : Type} (occurs : Ax → Anon → Prop) (localAxioms : Id → Ax → Prop) : Prop :=
  ∀ o p a b x, localAxioms o a → localAxioms p b → occurs a x → occurs b x → o = p

/-- The caller supplies already scoped axioms and evidence of separation.
This union needs neither retrieval order nor a recursion bound. -/
def axiomClosure {Anon : Type} (edge : Id → Id → Prop) (root : Id)
    (localAxioms : Id → Ax → Prop) (occurs : Ax → Anon → Prop)
    (_apart : Apart occurs localAxioms) : Ax → Prop :=
  fun a => ∃ o, Closure edge root o ∧ localAxioms o a

theorem axiomClosure_least {Anon : Type} {edge : Id → Id → Prop} {root : Id}
    {localAxioms : Id → Ax → Prop} {occurs : Ax → Anon → Prop}
    (apart : Apart occurs localAxioms) (S : Ax → Prop) :
    (∀ a, axiomClosure edge root localAxioms occurs apart a → S a) ↔
    (∀ o, Closure edge root o → ∀ a, localAxioms o a → S a) := by
  constructor
  · exact fun h o ho a ha => h a ⟨o, ho, ha⟩
  · rintro h a ⟨o, ho, ha⟩
    exact h o ho a ha

#print axioms least
#print axioms axiomClosure_least
end Imports
end L4Factoidal.OWL.Struct
