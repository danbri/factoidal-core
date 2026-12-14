/-
OWL 2 Structural Specification §2.1, Direct Semantics §§1, 2.3.7–2.5.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Replacing a set of axiom annotations can change structural identity.
After disambiguation, even different sets give the same truth conditions.
These laws compare local axiom sets or already standardized-apart closures
at a fixed vocabulary and datatype map. They give no permission to remove
declarations or annotation triples before parsing, check DL typing with
fewer declarations, change import resolution or infer RDF equivalence.
-/
import L4Factoidal.OWL.DirectOntologyLaws

namespace L4Factoidal.OWL.Mapping
open Struct Structural

/-! ## The annotation association and the other fields of an axiom -/

private def splitAxiom : Axiom → List Annotation × (List Annotation → Axiom)
  | .declaration a k i => (a, fun s => .declaration s k i)
  | .subClassOf a x y => (a, fun s => .subClassOf s x y)
  | .equivalentClasses a xs => (a, fun s => .equivalentClasses s xs)
  | .disjointClasses a xs => (a, fun s => .disjointClasses s xs)
  | .disjointUnion a c xs => (a, fun s => .disjointUnion s c xs)
  | .subObjectPropertyOf a sub sup => (a, fun s => .subObjectPropertyOf s sub sup)
  | .equivalentObjectProperties a ps => (a, fun s => .equivalentObjectProperties s ps)
  | .disjointObjectProperties a ps => (a, fun s => .disjointObjectProperties s ps)
  | .inverseObjectProperties a p q => (a, fun s => .inverseObjectProperties s p q)
  | .objectPropertyDomain a p c => (a, fun s => .objectPropertyDomain s p c)
  | .objectPropertyRange a p c => (a, fun s => .objectPropertyRange s p c)
  | .objectPropertyCharacteristic a k p => (a, fun s => .objectPropertyCharacteristic s k p)
  | .subDataPropertyOf a sub sup => (a, fun s => .subDataPropertyOf s sub sup)
  | .equivalentDataProperties a ps => (a, fun s => .equivalentDataProperties s ps)
  | .disjointDataProperties a ps => (a, fun s => .disjointDataProperties s ps)
  | .dataPropertyDomain a p c => (a, fun s => .dataPropertyDomain s p c)
  | .dataPropertyRange a p r => (a, fun s => .dataPropertyRange s p r)
  | .functionalDataProperty a p => (a, fun s => .functionalDataProperty s p)
  | .datatypeDefinition a d r => (a, fun s => .datatypeDefinition s d r)
  | .hasKey a c ps ds => (a, fun s => .hasKey s c ps ds)
  | .sameIndividual a xs => (a, fun s => .sameIndividual s xs)
  | .differentIndividuals a xs => (a, fun s => .differentIndividuals s xs)
  | .classAssertion a c x => (a, fun s => .classAssertion s c x)
  | .objectPropertyAssertion a p x y => (a, fun s => .objectPropertyAssertion s p x y)
  | .negativeObjectPropertyAssertion a p x y => (a, fun s => .negativeObjectPropertyAssertion s p x y)
  | .dataPropertyAssertion a p x l => (a, fun s => .dataPropertyAssertion s p x l)
  | .negativeDataPropertyAssertion a p x l => (a, fun s => .negativeDataPropertyAssertion s p x l)
  | .annotationAssertion a p x v => (a, fun s => .annotationAssertion s p x v)
  | .subAnnotationPropertyOf a sub sup => (a, fun s => .subAnnotationPropertyOf s sub sup)
  | .annotationPropertyDomain a p i => (a, fun s => .annotationPropertyDomain s p i)
  | .annotationPropertyRange a p i => (a, fun s => .annotationPropertyRange s p i)

def annotations (a : Axiom) : List Annotation := (splitAxiom a).1

/-- Replace just the outer association. Nested annotations in the
replacement are themselves preserved. -/
def decorate (anns : List Annotation) (a : Axiom) : Axiom := (splitAxiom a).2 anns

@[simp] theorem annotations_decorate (anns : List Annotation) (a : Axiom) :
    annotations (decorate anns a) = anns := by cases a <;> rfl

@[simp] theorem decorate_self (a : Axiom) : decorate (annotations a) a = a := by
  cases a <;> rfl

@[simp] theorem decorate_decorate (xs ys : List Annotation) (a : Axiom) :
    decorate xs (decorate ys a) = decorate xs a := by cases a <;> rfl

/-- The corresponding decomposition on structural identities. Here the
association is an arbitrary set of recursive annotation identities. -/
private def splitId : AxiomId → Annotations × (Annotations → AxiomId)
  | .declaration a k i => (a, fun s => .declaration s k i)
  | .subClassOf a x y => (a, fun s => .subClassOf s x y)
  | .equivalentClasses a xs => (a, fun s => .equivalentClasses s xs)
  | .disjointClasses a xs => (a, fun s => .disjointClasses s xs)
  | .disjointUnion a c xs => (a, fun s => .disjointUnion s c xs)
  | .subObjectPropertyOf a sub sup => (a, fun s => .subObjectPropertyOf s sub sup)
  | .equivalentObjectProperties a ps => (a, fun s => .equivalentObjectProperties s ps)
  | .disjointObjectProperties a ps => (a, fun s => .disjointObjectProperties s ps)
  | .inverseObjectProperties a p q => (a, fun s => .inverseObjectProperties s p q)
  | .objectPropertyDomain a p c => (a, fun s => .objectPropertyDomain s p c)
  | .objectPropertyRange a p c => (a, fun s => .objectPropertyRange s p c)
  | .objectPropertyCharacteristic a k p => (a, fun s => .objectPropertyCharacteristic s k p)
  | .subDataPropertyOf a sub sup => (a, fun s => .subDataPropertyOf s sub sup)
  | .equivalentDataProperties a ps => (a, fun s => .equivalentDataProperties s ps)
  | .disjointDataProperties a ps => (a, fun s => .disjointDataProperties s ps)
  | .dataPropertyDomain a p c => (a, fun s => .dataPropertyDomain s p c)
  | .dataPropertyRange a p r => (a, fun s => .dataPropertyRange s p r)
  | .functionalDataProperty a p => (a, fun s => .functionalDataProperty s p)
  | .datatypeDefinition a d r => (a, fun s => .datatypeDefinition s d r)
  | .hasKey a c ps ds => (a, fun s => .hasKey s c ps ds)
  | .sameIndividual a xs => (a, fun s => .sameIndividual s xs)
  | .differentIndividuals a xs => (a, fun s => .differentIndividuals s xs)
  | .classAssertion a c x => (a, fun s => .classAssertion s c x)
  | .objectPropertyAssertion a p x y => (a, fun s => .objectPropertyAssertion s p x y)
  | .negativeObjectPropertyAssertion a p x y => (a, fun s => .negativeObjectPropertyAssertion s p x y)
  | .dataPropertyAssertion a p x l => (a, fun s => .dataPropertyAssertion s p x l)
  | .negativeDataPropertyAssertion a p x l => (a, fun s => .negativeDataPropertyAssertion s p x l)
  | .annotationAssertion a p x v => (a, fun s => .annotationAssertion s p x v)
  | .subAnnotationPropertyOf a sub sup => (a, fun s => .subAnnotationPropertyOf s sub sup)
  | .annotationPropertyDomain a p i => (a, fun s => .annotationPropertyDomain s p i)
  | .annotationPropertyRange a p i => (a, fun s => .annotationPropertyRange s p i)

def decorateId (anns : Annotations) (a : AxiomId) : AxiomId := (splitId a).2 anns

theorem axiomId_decorate (xs : List Annotation) (a : Axiom) :
    axiomId (decorate xs a) = decorateId (images annotationId xs) (axiomId a) := by
  cases a <;> rfl

/-- This covers representatives differing in the underlying axiom as
well as in nested annotations, order or duplication of annotations. -/
theorem decorate_id_iff (xs ys : List Annotation) (a b : Axiom) :
    axiomId (decorate xs a) = axiomId (decorate ys b) ↔
      images annotationId xs = images annotationId ys ∧
      axiomId (decorate [] a) = axiomId (decorate [] b) := by
  have first (zs : List Annotation) (c : Axiom) :
      (splitId (axiomId (decorate zs c))).1 = images annotationId zs := by
    cases c <;> rfl
  constructor
  · intro eq
    constructor
    · simpa only [first] using congrArg (fun i => (splitId i).1) eq
    · simpa only [← axiomId_decorate, decorate_decorate] using
        congrArg (decorateId (images annotationId [])) eq
  · rintro ⟨anns, body⟩
    simpa only [← axiomId_decorate, decorate_decorate] using
      congr (congrArg decorateId anns) body

/-! ## Logical axiom coverage -/

/-- These five syntactic forms impose no truth condition under
Direct Semantics §1. A tautological logical axiom still counts as logical. -/
def Inert : Axiom → Prop
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => True
  | _ => False

@[simp] theorem inert_decorate (xs : List Annotation) (a : Axiom) :
    Inert (decorate xs a) ↔ Inert a := by cases a <;> rfl

/-- Logical structural identities after forgetting only the outer
annotation association. Distinct decorated copies can have one image. -/
def Contents (O : DS.Ontology) : AxiomId → Prop :=
  image (fun a => axiomId (decorate [] a)) (fun a => O a ∧ ¬ Inert a)

def Correspond (P Q : DS.Ontology) : Prop := Contents P = Contents Q

variable {P Q R S : DS.Ontology}

theorem correspond_iff :
    Correspond P Q ↔ SameElements (fun a => axiomId (decorate [] a))
      (fun a => P a ∧ ¬ Inert a) (fun a => Q a ∧ ¬ Inert a) :=
  image_eq_iff ..

theorem Correspond.refl (P : DS.Ontology) : Correspond P P := rfl

theorem Correspond.symm (h : Correspond P Q) : Correspond Q P := Eq.symm h

theorem Correspond.trans (h : Correspond P Q) (g : Correspond Q R) :
    Correspond P R := Eq.trans h g

/-- A source axiom may give rise to multiple annotated copies.
Completeness below rules out dropping any source axiom in this step. -/
def Decorations (P : DS.Ontology) (choose : Axiom → List Annotation → Prop) :
    DS.Ontology := fun b => ∃ a, P a ∧ ∃ xs, choose a xs ∧ decorate xs a = b

theorem correspond_decorations (choose : Axiom → List Annotation → Prop)
    (complete : ∀ a, P a → ∃ xs, choose a xs) :
    Correspond P (Decorations P choose) := by
  apply correspond_iff.mpr
  constructor
  · rintro a ⟨ha, active⟩
    obtain ⟨xs, hx⟩ := complete a ha
    exact ⟨decorate xs a, ⟨⟨a, ha, xs, hx, rfl⟩, by simpa⟩, by simp⟩
  · rintro _ ⟨⟨a, ha, xs, _, rfl⟩, active⟩
    exact ⟨a, ⟨ha, by simpa using active⟩, by simp⟩

theorem correspond_map (P : DS.Ontology) (f : Axiom → List Annotation) :
    Correspond P (image (fun a => decorate (f a) a) P) := by
  have eq : image (fun a => decorate (f a) a) P = Decorations P (fun a xs => xs = f a) := by
    funext b
    simp only [Decorations, image, exists_eq_left]
  rw [eq]
  exact correspond_decorations _ (fun a _ => ⟨f a, rfl⟩)

theorem correspond_add_inert (P : DS.Ontology) (h : ∀ a, Q a → Inert a) :
    Correspond P (fun a => P a ∨ Q a) := by
  apply correspond_iff.mpr
  constructor
  · rintro a ⟨ha, active⟩
    exact ⟨a, ⟨Or.inl ha, active⟩, rfl⟩
  · rintro a ⟨ha, active⟩
    exact ⟨a, ⟨ha.resolve_right (fun hq => active (h a hq)), active⟩, rfl⟩

/-- Local correspondence suffices on reachable documents, even with
cyclic imports. Each side must still be standardized apart separately.
The resolution relation and anonymous labels in logical bodies stay fixed. -/
theorem correspond_axiomClosure {Id Anon : Type} {edge : Id → Id → Prop} {root : Id}
    {source target : Id → DS.Ontology} {occurs : Axiom → Anon → Prop}
    (left : Imports.Apart occurs source) (right : Imports.Apart occurs target)
    (h : ∀ j, Imports.Closure edge root j → Correspond (source j) (target j)) :
    Correspond (Imports.axiomClosure edge root source occurs left)
      (Imports.axiomClosure edge root target occurs right) := by
  apply correspond_iff.mpr
  constructor
  · rintro a ⟨⟨j, hj, ha⟩, active⟩
    obtain ⟨b, ⟨hb, active'⟩, eq⟩ := (correspond_iff.mp (h j hj)).1 a ⟨ha, active⟩
    exact ⟨b, ⟨⟨j, hj, hb⟩, active'⟩, eq⟩
  · rintro b ⟨⟨j, hj, hb⟩, active⟩
    obtain ⟨a, ⟨ha, active'⟩, eq⟩ := (correspond_iff.mp (h j hj)).2 b ⟨hb, active⟩
    exact ⟨a, ⟨⟨j, hj, ha⟩, active'⟩, eq⟩

/-! ## Direct Semantics at fixed vocabulary -/

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
variable (I : DS.Interpretation v Obj Data)

@[simp] theorem holds_decorate (xs : List Annotation) (a : Axiom) :
    I.holds (decorate xs a) ↔ I.holds a := by cases a <;> rfl

theorem Inert.holds {a : Axiom} (h : Inert a) : I.holds a := by
  cases a <;> simp only [Inert] at h <;> first | contradiction | exact True.intro

theorem satisfies_iff_contents (P : DS.Ontology) :
    I.Satisfies P ↔ ∀ i, Contents P i → I.holdsId i := by
  constructor
  · rintro hp _ ⟨a, ⟨ha, _⟩, rfl⟩
    exact (I.holdsId_iff _).mpr ((holds_decorate I [] a).mpr (hp a ha))
  · intro h a ha
    by_cases inert : Inert a
    · exact inert.holds I
    · exact (holds_decorate I [] a).mp
        ((I.holdsId_iff _).mp (h _ ⟨a, ⟨ha, inert⟩, rfl⟩))

theorem Correspond.satisfies (h : Correspond P Q) : I.Satisfies P ↔ I.Satisfies Q := by
  rw [satisfies_iff_contents, satisfies_iff_contents, show Contents P = Contents Q from h]

theorem Correspond.model (h : Correspond P Q) : I.Model P ↔ I.Model Q :=
  exists_congr fun σ => h.satisfies (I.reassign σ)

variable (v : DS.Vocabulary D)

theorem Correspond.satisfiable (h : Correspond P Q) :
    DS.Satisfiable v P ↔ DS.Satisfiable v Q :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun J => h.model J

theorem Correspond.equivalent (h : Correspond P Q) : DS.Equivalent v P Q :=
  ⟨fun _ _ J => (h.model J).mp, fun _ _ J => (h.model J).mpr⟩

theorem Correspond.entails (left : Correspond P Q) (right : Correspond R S) :
    DS.Entails v P R ↔ DS.Entails v Q S :=
  ⟨fun h o d J m => (right.model J).mp (h o d J ((left.model J).mpr m)),
   fun h o d J m => (right.model J).mpr (h o d J ((left.model J).mp m))⟩

#print axioms decorate_id_iff
#print axioms correspond_decorations
#print axioms correspond_add_inert
#print axioms correspond_axiomClosure
#print axioms holds_decorate
#print axioms Correspond.satisfies
#print axioms Correspond.model
#print axioms Correspond.satisfiable
#print axioms Correspond.entails

end L4Factoidal.OWL.Mapping
