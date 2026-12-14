/-
OWL 2 Structural Specification, Second Edition (2012), §11.2,
Restrictions on the Usage of Anonymous Individuals.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Ax is the structural axiom closure with anonymous individuals already
standardised apart. These restrictions are independent of the choice of
an interpretation, including any possible equality of named individuals.
-/
import L4Factoidal.OWL.GlobalPositions

namespace L4Factoidal.OWL.Struct.DL
open Structural

namespace Anon

def Named : Individual → Prop
  | .named _ => True
  | .anon _ => False

/-- Read "occurs ... in an axiom" literally. An annotation value can itself
be an anonymous individual (§10), including on a nested annotation. -/
def NoAnonAnnotations (anns : Annotations) : Prop :=
  ∀ a, anns a → Arity.AllNodes (Arity.node annotationView)
    (fun head _ => match head.2 with | .anon _ => False | .iri _ | .lit _ => True) a

def AxiomPositions : AxiomId → Prop
  | .sameIndividual anns is | .differentIndividuals anns is =>
    NoAnonAnnotations anns ∧ ∀ i, is i → Named i
  | .negativeObjectPropertyAssertion anns _ i j => NoAnonAnnotations anns ∧ Named i ∧ Named j
  | .negativeDataPropertyAssertion anns _ i _ => NoAnonAnnotations anns ∧ Named i
  | .declaration .. | .subClassOf .. | .equivalentClasses .. | .disjointClasses ..
  | .disjointUnion .. | .subObjectPropertyOf .. | .equivalentObjectProperties ..
  | .disjointObjectProperties .. | .inverseObjectProperties .. | .objectPropertyDomain ..
  | .objectPropertyRange .. | .objectPropertyCharacteristic .. | .subDataPropertyOf ..
  | .equivalentDataProperties .. | .disjointDataProperties .. | .dataPropertyDomain ..
  | .dataPropertyRange .. | .functionalDataProperty .. | .datatypeDefinition .. | .hasKey ..
  | .classAssertion .. | .objectPropertyAssertion .. | .dataPropertyAssertion ..
  | .annotationAssertion .. | .subAnnotationPropertyOf .. | .annotationPropertyDomain ..
  | .annotationPropertyRange .. => True

def ClassPositions : ClassHead → Prop
  | .oneOf is => ∀ i, is i → Named i
  | .hasValue _ i => Named i
  | .cls _ | .intersection | .union | .complement | .someValuesFrom _ | .allValuesFrom _
  | .hasSelf _ | .minCard .. | .maxCard .. | .exactCard .. | .dataSomeValuesFrom ..
  | .dataAllValuesFrom .. | .dataHasValue .. | .dataMinCard .. | .dataMaxCard ..
  | .dataExactCard .. => True

def Positions (a : AxiomId) : Prop :=
  AxiomPositions a ∧ Position.EveryClass (Position.InClass ClassPositions) a

/-- Both orientations of a positive object property assertion count.
The two endpoints alone determine adjacency. The entire assertion,
including role, order and annotations, determines its identity. -/
def Joins (x y : Individual) : AxiomId → Prop
  | .objectPropertyAssertion _ _ u w => (u = x ∧ w = y) ∨ (u = y ∧ w = x)
  | _ => False

def Edge (ax : AxiomId → Prop) (x y : String) : Prop :=
  ∃ a, ax a ∧ Joins (.anon x) (.anon y) a

theorem edge_symm {ax : AxiomId → Prop} {x y : String} (h : Edge ax x y) : Edge ax y x := by
  obtain ⟨a, ha, j⟩ := h
  refine ⟨a, ha, ?_⟩
  cases a <;> simp only [Joins] at j ⊢ <;> exact Or.symm j

/-- Finite walks, including the empty walk. -/
inductive Reach (E : String → String → Prop) (x : String) : String → Prop where
  | refl : Reach E x x
  | step {y z} : Reach E x y → E y z → Reach E x z

def Cut (ax : AxiomId → Prop) (x y u w : String) : Prop :=
  Edge ax u w ∧ ¬ ((u = x ∧ w = y) ∨ (u = y ∧ w = x))

/-- The undirected forest criterion that every edge is a bridge. A loop
would still have the empty walk between its endpoints after deletion. -/
def Forest (ax : AxiomId → Prop) : Prop :=
  ∀ x y, Edge ax x y → ¬ Reach (Cut ax x y) x y

def AtMostOne (p : AxiomId → Prop) : Prop :=
  ∀ a b, p a → p b → a = b

/-- A second labelled edge between the same endpoints is separately
forbidden, even though it does not change the adjacency relation. -/
def Unique (ax : AxiomId → Prop) : Prop :=
  ∀ x y, AtMostOne (fun a => ax a ∧ Joins (.anon x) (.anon y) a)

def Attachment (ax : AxiomId → Prop) (x : String) (a : AxiomId) : Prop :=
  ax a ∧ ∃ i, Joins (.anon x) (.named i) a

/-- The final bullet asks for at least one suitable vertex per component.
We quantify over all labels. An absent label adds only an isolated vertex
with no attachments and witnesses its own bound. A vertex occurring only
in assertions with named individuals is also isolated, but its attachments
still count. See GlobalAnonymousTests for the Francis example. -/
def NamedBound (ax : AxiomId → Prop) : Prop :=
  ∀ x, ∃ y, Reach (Edge ax) x y ∧ AtMostOne (Attachment ax y)

theorem isolated_bound {ax : AxiomId → Prop} (h : NamedBound ax) {x : String}
    (isolated : ∀ y, ¬ Edge ax x y) : AtMostOne (Attachment ax x) := by
  obtain ⟨y, path, bound⟩ := h x
  have eq : x = y := by
    clear bound
    induction path with
    | refl => rfl
    | step _ edge ih => exact (isolated _ (ih.symm ▸ edge)).elim
  exact eq.symm ▸ bound

end Anon

/-- The anonymous individual restrictions alone, on the same Ax as
all other global restrictions. -/
def Anonymous (ax : AxiomId → Prop) : Prop :=
  (∀ a, ax a → Anon.Positions a) ∧ Anon.Forest ax ∧ Anon.Unique ax ∧ Anon.NamedBound ax

#print axioms Anon.edge_symm
#print axioms Anon.isolated_bound

end L4Factoidal.OWL.Struct.DL
