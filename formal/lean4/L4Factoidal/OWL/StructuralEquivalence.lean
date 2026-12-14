/-
OWL 2 Structural Specification §2.1, §§5–10, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Structural_Specification

Each constructor is a distinct UML class, with a separate field for
each named association. Unordered fields denote sets of structural
identities. Only the ordered, nonunique fields in Figures 10 and 14
retain sequence order and multiplicity. This defines identity on the
written syntax trees in StructuralSpec. Grammar arities, typing, lexical
validity and blank-node separation between documents are other conditions.
-/
import L4Factoidal.OWL.StructuralSpec
import L4Factoidal.OWL.DirectData

namespace L4Factoidal.OWL.Struct.Structural
open L4Factoidal.RDF

variable {α β : Type}

/-- The set represented by a written operand group. -/
def members (xs : List α) (x : α) : Prop := x ∈ xs

def image (f : α → β) (xs : α → Prop) (y : β) : Prop := ∃ x, xs x ∧ f x = y

def images (f : α → β) (xs : List α) : β → Prop := image f (members xs)

/-- §2.1. Each element must have a matching element in the other
association, in both directions. Neither order nor a count enters. -/
theorem image_eq_iff (f : α → β) (xs ys : α → Prop) :
    image f xs = image f ys ↔
      (∀ x, xs x → ∃ y, ys y ∧ f x = f y) ∧ ∀ y, ys y → ∃ x, xs x ∧ f x = f y := by
  constructor
  · intro h
    constructor
    · intro x hx
      have mem : image f xs (f x) := ⟨x, hx, rfl⟩
      rw [h] at mem
      obtain ⟨y, hy, eq⟩ := mem
      exact ⟨y, hy, eq.symm⟩
    · intro y hy
      have mem : image f ys (f y) := ⟨y, hy, rfl⟩
      rwa [← h] at mem
  · rintro ⟨left, right⟩
    funext z
    apply propext
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, eq⟩ := left x hx
      exact ⟨y, hy, eq.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact right y hy

/-- A root carries all its non-recursive fields. In each recursive
syntax type the constructor has at most one recursive association.
An obligatory child gives a singleton. An optional child gives a set
of size zero or one. All remaining recursive associations are sets. -/
structure View (α β : Type) where
  label : β
  children : α → Prop

namespace View

variable (v : α → View α β)

/-- One step of §2.1 with a candidate relation on the children. -/
def Step (R : α → α → Prop) (a b : α) : Prop :=
  (v a).label = (v b).label ∧
  (∀ x, (v a).children x → ∃ y, (v b).children y ∧ R x y) ∧
  (∀ y, (v b).children y → ∃ x, (v a).children x ∧ R x y)

/-- A bisimulation witnesses the recursive matching conditions at
every depth. This definition needs no depth bound or order of traversal. -/
def Same (a b : α) : Prop :=
  ∃ R : α → α → Prop, R a b ∧ ∀ x y, R x y → Step v R x y

theorem unfoldSame {a b : α} (h : Same v a b) : Step v (Same v) a b := by
  obtain ⟨R, hab, step⟩ := h
  obtain ⟨eq, left, right⟩ := step _ _ hab
  refine ⟨eq, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := left _ hx
    exact ⟨y, hy, R, hxy, step⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := right _ hy
    exact ⟨x, hx, R, hxy, step⟩

theorem same_iff (a b : α) : Same v a b ↔ Step v (Same v) a b := by
  refine ⟨unfoldSame v, fun h => ?_⟩
  refine ⟨Step v (Same v), h, ?_⟩
  rintro x y ⟨eq, left, right⟩
  refine ⟨eq, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := left _ hp
    exact ⟨q, hq, unfoldSame v hpq⟩
  · intro q hq
    obtain ⟨p, hp, hpq⟩ := right _ hq
    exact ⟨p, hp, unfoldSame v hpq⟩

theorem equivalence : Equivalence (Same v) where
  refl a := ⟨Eq, rfl, by
    rintro x _ rfl
    exact ⟨rfl, fun y hy => ⟨y, hy, rfl⟩, fun y hy => ⟨y, hy, rfl⟩⟩⟩
  symm := by
    rintro a b ⟨R, hab, step⟩
    refine ⟨fun x y => R y x, hab, ?_⟩
    intro x y hyx
    obtain ⟨eq, left, right⟩ := step y x hyx
    exact ⟨eq.symm, right, left⟩
  trans := by
    rintro a b c ⟨R, hab, stepR⟩ ⟨S, hbc, stepS⟩
    refine ⟨fun x z => ∃ y, R x y ∧ S y z, ⟨b, hab, hbc⟩, ?_⟩
    rintro x z ⟨y, hxy, hyz⟩
    obtain ⟨eqR, leftR, rightR⟩ := stepR _ _ hxy
    obtain ⟨eqS, leftS, rightS⟩ := stepS _ _ hyz
    refine ⟨eqR.trans eqS, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, hpq⟩ := leftR _ hp
      obtain ⟨r, hr, hqr⟩ := leftS _ hq
      exact ⟨r, hr, q, hpq, hqr⟩
    · intro r hr
      obtain ⟨q, hq, hqr⟩ := rightS _ hr
      obtain ⟨p, hp, hpq⟩ := rightR _ hq
      exact ⟨p, hp, q, hpq, hqr⟩

def setoid : Setoid α := ⟨Same v, equivalence v⟩

def identity : α → Quotient (setoid v) := Quotient.mk _

/-- Equality of identities is equivalent to the same constructor,
equal non-recursive associations and equal sets of child identities. -/
theorem identity_eq_iff (a b : α) :
    identity v a = identity v b ↔ (v a).label = (v b).label ∧
      image (identity v) (v a).children = image (identity v) (v b).children := by
  have same (x y : α) : identity v x = identity v y ↔ Same v x y :=
    ⟨Quotient.exact, fun h => @Quotient.sound _ (setoid v) x y h⟩
  rw [same, same_iff, image_eq_iff]
  simp only [Step, same]

end View

/-! ## Data ranges, Figures 2 and 6 -/

/-- Expand §5.7 abbreviations before comparing datatype and lexical form.
A bare string in the source must already be expanded to rdf:PlainLiteral.
The second component keeps RDF 1.2 directional terms outside the OWL
alphabet distinct even on the wider carrier of the syntax trees. -/
abbrev LiteralId := (WfIri × String) × Option (TextDirection × Option String)

def literalId (l : WfLiteral) : LiteralId :=
  (DS.literalTerm l, l.val.direction.map (fun d => (d, l.val.langTag)))

def facetId (p : WfIri × WfLiteral) : WfIri × LiteralId := (p.1, literalId p.2)

inductive RangeHead where
  | datatype (dt : WfIri)
  | intersection
  | union
  | complement
  | oneOf (lits : LiteralId → Prop)
  | restriction (dt : WfIri) (facets : WfIri × LiteralId → Prop)

def rangeView : DataRange → View DataRange RangeHead
  | .datatype dt => ⟨.datatype dt, fun _ => False⟩
  | .intersection xs => ⟨.intersection, members xs⟩
  | .union xs => ⟨.union, members xs⟩
  | .complement x => ⟨.complement, fun y => y = x⟩
  | .oneOf xs => ⟨.oneOf (images literalId xs), fun _ => False⟩
  | .restriction dt xs => ⟨.restriction dt (images facetId xs), fun _ => False⟩

abbrev RangeId := Quotient (View.setoid rangeView)
def rangeId : DataRange → RangeId := View.identity rangeView

theorem rangeId_eq_iff (x y : DataRange) :
    rangeId x = rangeId y ↔ (rangeView x).label = (rangeView y).label ∧
      image rangeId (rangeView x).children = image rangeId (rangeView y).children :=
  View.identity_eq_iff rangeView x y

/-! ## Class expressions, Figures 7–11 -/

inductive ClassHead where
  | cls (c : WfIri)
  | intersection
  | union
  | complement
  | oneOf (inds : Individual → Prop)
  | someValuesFrom (ope : ObjPropExpr)
  | allValuesFrom (ope : ObjPropExpr)
  | hasValue (ope : ObjPropExpr) (ind : Individual)
  | hasSelf (ope : ObjPropExpr)
  | minCard (n : Nat) (ope : ObjPropExpr)
  | maxCard (n : Nat) (ope : ObjPropExpr)
  | exactCard (n : Nat) (ope : ObjPropExpr)
  | dataSomeValuesFrom (dpes : List WfIri) (dr : RangeId)
  | dataAllValuesFrom (dpes : List WfIri) (dr : RangeId)
  | dataHasValue (dp : WfIri) (lit : LiteralId)
  | dataMinCard (n : Nat) (dp : WfIri) (dr : Option RangeId)
  | dataMaxCard (n : Nat) (dp : WfIri) (dr : Option RangeId)
  | dataExactCard (n : Nat) (dp : WfIri) (dr : Option RangeId)

def classView : ClassExpr → View ClassExpr ClassHead
  | .cls i => ⟨.cls i, fun _ => False⟩
  | .intersection xs => ⟨.intersection, members xs⟩
  | .union xs => ⟨.union, members xs⟩
  | .complement x => ⟨.complement, fun y => y = x⟩
  | .oneOf xs => ⟨.oneOf (members xs), fun _ => False⟩
  | .someValuesFrom p x => ⟨.someValuesFrom p, fun y => y = x⟩
  | .allValuesFrom p x => ⟨.allValuesFrom p, fun y => y = x⟩
  | .hasValue p i => ⟨.hasValue p i, fun _ => False⟩
  | .hasSelf p => ⟨.hasSelf p, fun _ => False⟩
  | .minCard n p o => ⟨.minCard n p, fun x => o = some x⟩
  | .maxCard n p o => ⟨.maxCard n p, fun x => o = some x⟩
  | .exactCard n p o => ⟨.exactCard n p, fun x => o = some x⟩
  | .dataSomeValuesFrom ps r => ⟨.dataSomeValuesFrom ps (rangeId r), fun _ => False⟩
  | .dataAllValuesFrom ps r => ⟨.dataAllValuesFrom ps (rangeId r), fun _ => False⟩
  | .dataHasValue p l => ⟨.dataHasValue p (literalId l), fun _ => False⟩
  | .dataMinCard n p o => ⟨.dataMinCard n p (o.map rangeId), fun _ => False⟩
  | .dataMaxCard n p o => ⟨.dataMaxCard n p (o.map rangeId), fun _ => False⟩
  | .dataExactCard n p o => ⟨.dataExactCard n p (o.map rangeId), fun _ => False⟩

abbrev ClassId := Quotient (View.setoid classView)
def classId : ClassExpr → ClassId := View.identity classView

theorem classId_eq_iff (x y : ClassExpr) :
    classId x = classId y ↔ (classView x).label = (classView y).label ∧
      image classId (classView x).children = image classId (classView y).children :=
  View.identity_eq_iff classView x y

/-! ## Annotations, Figures 22–23 -/

inductive ValueId where
  | iri (i : WfIri)
  | anon (label : String)
  | lit (l : LiteralId)

def valueId : AnnValue → ValueId
  | .iri i => .iri i
  | .anon b => .anon b
  | .lit l => .lit (literalId l)

def annotationView : Annotation → View Annotation (WfIri × ValueId)
  | .mk anns p val => ⟨(p, valueId val), members anns⟩

abbrev AnnotationId := Quotient (View.setoid annotationView)
def annotationId : Annotation → AnnotationId := View.identity annotationView

theorem annotationId_eq_iff (xs ys : List Annotation) (p q : WfIri) (a b : AnnValue) :
    annotationId (.mk xs p a) = annotationId (.mk ys q b) ↔
      (p = q ∧ valueId a = valueId b) ∧ images annotationId xs = images annotationId ys := by
  rw [show annotationId = View.identity annotationView from rfl, View.identity_eq_iff]
  simp only [annotationView, Prod.mk.injEq]
  rfl

/-! ## Axioms, Figures 3 and 12–23 -/

/-- Figure 14 uses one ordered, nonunique association for the subproperty
expressions. A simple inclusion has exactly one operand. A well-formed
property chain has at least two. The two roles of InverseObjectProperties
are separately named, so a swap changes its structural identity. -/
def subOperands : SubObjProp → List ObjPropExpr
  | .single p => [p]
  | .chain ps => ps

abbrev Annotations := AnnotationId → Prop

inductive AxiomId where
  | declaration (anns : Annotations) (kind : EntityKind) (iri : WfIri)
  | subClassOf (anns : Annotations) (sub sup : ClassId)
  | equivalentClasses (anns : Annotations) (ces : ClassId → Prop)
  | disjointClasses (anns : Annotations) (ces : ClassId → Prop)
  | disjointUnion (anns : Annotations) (c : WfIri) (ces : ClassId → Prop)
  | subObjectPropertyOf (anns : Annotations) (sub : List ObjPropExpr) (sup : ObjPropExpr)
  | equivalentObjectProperties (anns : Annotations) (opes : ObjPropExpr → Prop)
  | disjointObjectProperties (anns : Annotations) (opes : ObjPropExpr → Prop)
  | inverseObjectProperties (anns : Annotations) (a b : ObjPropExpr)
  | objectPropertyDomain (anns : Annotations) (ope : ObjPropExpr) (ce : ClassId)
  | objectPropertyRange (anns : Annotations) (ope : ObjPropExpr) (ce : ClassId)
  | objectPropertyCharacteristic (anns : Annotations) (ch : ObjPropChar) (ope : ObjPropExpr)
  | subDataPropertyOf (anns : Annotations) (sub sup : WfIri)
  | equivalentDataProperties (anns : Annotations) (dps : WfIri → Prop)
  | disjointDataProperties (anns : Annotations) (dps : WfIri → Prop)
  | dataPropertyDomain (anns : Annotations) (dp : WfIri) (ce : ClassId)
  | dataPropertyRange (anns : Annotations) (dp : WfIri) (dr : RangeId)
  | functionalDataProperty (anns : Annotations) (dp : WfIri)
  | datatypeDefinition (anns : Annotations) (dt : WfIri) (dr : RangeId)
  | hasKey (anns : Annotations) (ce : ClassId) (opes : ObjPropExpr → Prop) (dps : WfIri → Prop)
  | sameIndividual (anns : Annotations) (inds : Individual → Prop)
  | differentIndividuals (anns : Annotations) (inds : Individual → Prop)
  | classAssertion (anns : Annotations) (ce : ClassId) (ind : Individual)
  | objectPropertyAssertion (anns : Annotations) (ope : ObjPropExpr) (src tgt : Individual)
  | negativeObjectPropertyAssertion (anns : Annotations) (ope : ObjPropExpr) (src tgt : Individual)
  | dataPropertyAssertion (anns : Annotations) (dp : WfIri) (src : Individual) (lit : LiteralId)
  | negativeDataPropertyAssertion (anns : Annotations) (dp : WfIri) (src : Individual) (lit : LiteralId)
  | annotationAssertion (anns : Annotations) (prop : WfIri) (subject : Individual) (value : ValueId)
  | subAnnotationPropertyOf (anns : Annotations) (sub sup : WfIri)
  | annotationPropertyDomain (anns : Annotations) (prop : WfIri) (dom : WfIri)
  | annotationPropertyRange (anns : Annotations) (prop : WfIri) (rng : WfIri)

def axiomId : Axiom → AxiomId
  | .declaration a k i => .declaration (images annotationId a) k i
  | .subClassOf a x y => .subClassOf (images annotationId a) (classId x) (classId y)
  | .equivalentClasses a xs => .equivalentClasses (images annotationId a) (images classId xs)
  | .disjointClasses a xs => .disjointClasses (images annotationId a) (images classId xs)
  | .disjointUnion a c xs => .disjointUnion (images annotationId a) c (images classId xs)
  | .subObjectPropertyOf a sub sup => .subObjectPropertyOf (images annotationId a) (subOperands sub) sup
  | .equivalentObjectProperties a ps => .equivalentObjectProperties (images annotationId a) (members ps)
  | .disjointObjectProperties a ps => .disjointObjectProperties (images annotationId a) (members ps)
  | .inverseObjectProperties a p q => .inverseObjectProperties (images annotationId a) p q
  | .objectPropertyDomain a p c => .objectPropertyDomain (images annotationId a) p (classId c)
  | .objectPropertyRange a p c => .objectPropertyRange (images annotationId a) p (classId c)
  | .objectPropertyCharacteristic a k p => .objectPropertyCharacteristic (images annotationId a) k p
  | .subDataPropertyOf a sub sup => .subDataPropertyOf (images annotationId a) sub sup
  | .equivalentDataProperties a ps => .equivalentDataProperties (images annotationId a) (members ps)
  | .disjointDataProperties a ps => .disjointDataProperties (images annotationId a) (members ps)
  | .dataPropertyDomain a p c => .dataPropertyDomain (images annotationId a) p (classId c)
  | .dataPropertyRange a p r => .dataPropertyRange (images annotationId a) p (rangeId r)
  | .functionalDataProperty a p => .functionalDataProperty (images annotationId a) p
  | .datatypeDefinition a d r => .datatypeDefinition (images annotationId a) d (rangeId r)
  | .hasKey a c ps ds => .hasKey (images annotationId a) (classId c) (members ps) (members ds)
  | .sameIndividual a xs => .sameIndividual (images annotationId a) (members xs)
  | .differentIndividuals a xs => .differentIndividuals (images annotationId a) (members xs)
  | .classAssertion a c x => .classAssertion (images annotationId a) (classId c) x
  | .objectPropertyAssertion a p x y => .objectPropertyAssertion (images annotationId a) p x y
  | .negativeObjectPropertyAssertion a p x y =>
    .negativeObjectPropertyAssertion (images annotationId a) p x y
  | .dataPropertyAssertion a p x l => .dataPropertyAssertion (images annotationId a) p x (literalId l)
  | .negativeDataPropertyAssertion a p x l =>
    .negativeDataPropertyAssertion (images annotationId a) p x (literalId l)
  | .annotationAssertion a p x v => .annotationAssertion (images annotationId a) p x (valueId v)
  | .subAnnotationPropertyOf a sub sup => .subAnnotationPropertyOf (images annotationId a) sub sup
  | .annotationPropertyDomain a p i => .annotationPropertyDomain (images annotationId a) p i
  | .annotationPropertyRange a p i => .annotationPropertyRange (images annotationId a) p i

/-! ## Ontology objects, Figure 1 -/

/-- §2.1 gives the same test for each unordered association. -/
def SameElements (f : α → β) (xs ys : α → Prop) : Prop :=
  (∀ x, xs x → ∃ y, ys y ∧ f x = f y) ∧ ∀ y, ys y → ∃ x, xs x ∧ f x = f y

/-- All three ontology collections are sets. Imports here are direct
document IRIs. The derived associations require a resolution relation. -/
def ontologyId (o : OntologyDen Axiom Annotation) : OntologyDen AxiomId AnnotationId where
  iri := o.iri
  versionIri := o.versionIri
  imports := o.imports
  annotations := image annotationId o.annotations
  axioms := image axiomId o.axioms

theorem ontologyId_eq_iff (x y : OntologyDen Axiom Annotation) :
    ontologyId x = ontologyId y ↔
      x.iri = y.iri ∧ x.versionIri = y.versionIri ∧
      (∀ i, x.imports i ↔ y.imports i) ∧
      SameElements annotationId x.annotations y.annotations ∧
      SameElements axiomId x.axioms y.axioms := by
  have imports : x.imports = y.imports ↔ ∀ i, x.imports i ↔ y.imports i :=
    ⟨fun h i => Iff.of_eq (congrFun h i), fun h => funext fun i => propext (h i)⟩
  simp only [ontologyId, OntologyDen.mk.injEq, image_eq_iff, SameElements, imports]

theorem ontology_equivalence :
    Equivalence (fun x y => ontologyId x = ontologyId y) :=
  ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Derived direct import edges are invariant when resolving the
same document IRIs. This does not require resolution to be functional. -/
theorem directly_iff {Id : Type} (doc : Id → OntologyDen Axiom Annotation)
    (resolve : WfIri → Id → Prop) (i j : Id) :
    Imports.Directly (fun k => ontologyId (doc k)) resolve i j ↔
      Imports.Directly doc resolve i j := Iff.rfl

/-- Even cycles in the import graph are unaffected by taking
structural identities of axioms and annotations. -/
theorem closure_iff {Id : Type} (doc : Id → OntologyDen Axiom Annotation)
    (resolve : WfIri → Id → Prop) (i j : Id) :
    Imports.Closure (Imports.Directly (fun k => ontologyId (doc k)) resolve) i j ↔
      Imports.Closure (Imports.Directly doc resolve) i j := Iff.rfl

/-- A structural image commutes with the union over the imports closure.
The scoped source and image each require the separation premise of §3.4. -/
theorem axiomClosure_image {Id Anon : Type} (edge : Id → Id → Prop) (root : Id)
    (localAxioms : Id → Axiom → Prop) (occurs : Axiom → Anon → Prop)
    (occursId : AxiomId → Anon → Prop) (apart : Imports.Apart occurs localAxioms)
    (apartId : Imports.Apart occursId (fun o => image axiomId (localAxioms o))) :
    image axiomId (Imports.axiomClosure edge root localAxioms occurs apart) =
      Imports.axiomClosure edge root (fun o => image axiomId (localAxioms o)) occursId apartId := by
  funext id
  apply propext
  constructor
  · rintro ⟨a, ⟨o, reachable, localMem⟩, eq⟩
    exact ⟨o, reachable, a, localMem, eq⟩
  · rintro ⟨o, reachable, a, localMem, eq⟩
    exact ⟨a, ⟨o, reachable, localMem⟩, eq⟩

/-! ## Constructor laws -/

theorem union_eq_iff (xs ys : List ClassExpr) :
    classId (.union xs) = classId (.union ys) ↔
      SameElements classId (members xs) (members ys) := by
  rw [classId_eq_iff, image_eq_iff]
  exact and_iff_right rfl

theorem chain_eq_iff (xs ys : List ObjPropExpr) (p : ObjPropExpr) :
    axiomId (.subObjectPropertyOf [] (.chain xs) p) =
      axiomId (.subObjectPropertyOf [] (.chain ys) p) ↔ xs = ys := by
  simp [axiomId, subOperands]

theorem dataSome_eq_iff (ps qs : List WfIri) (d e : DataRange) :
    classId (.dataSomeValuesFrom ps d) = classId (.dataSomeValuesFrom qs e) ↔
      ps = qs ∧ rangeId d = rangeId e := by
  rw [classId_eq_iff]
  simp [classView]

/-- The OWL vocabulary has no directional literals. Equality on the
ordinary carrier compares datatype and lexical form after expansion. -/
theorem literalId_eq_iff {l m : WfLiteral} (hl : l.val.direction = none)
    (hm : m.val.direction = none) :
    literalId l = literalId m ↔
      (DS.literalTerm l).1 = (DS.literalTerm m).1 ∧ (DS.literalTerm l).2 = (DS.literalTerm m).2 := by
  simp only [literalId, hl, hm, Option.map_none, Prod.mk.injEq, and_true]
  exact Prod.ext_iff

#print axioms image_eq_iff
#print axioms View.equivalence
#print axioms View.identity_eq_iff
#print axioms rangeId_eq_iff
#print axioms classId_eq_iff
#print axioms annotationId_eq_iff
#print axioms ontologyId_eq_iff
#print axioms ontology_equivalence
#print axioms closure_iff
#print axioms axiomClosure_image
#print axioms union_eq_iff
#print axioms chain_eq_iff
#print axioms dataSome_eq_iff
#print axioms literalId_eq_iff

end L4Factoidal.OWL.Struct.Structural
