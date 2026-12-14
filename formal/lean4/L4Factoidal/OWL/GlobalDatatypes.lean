/-
OWL 2 Structural Specification §11.2, Restrictions on Datatypes,
second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Ax is the set of structural axiom identities in the axiom closure.
The standard predicate names the datatypes in the OWL 2 datatype map
of §4. It excludes rdfs:Literal. The syntax and profile conditions on
literals, facets and declarations apply separately.
-/
import L4Factoidal.OWL.StructuralArity

namespace L4Factoidal.OWL.Struct.DL
open L4Factoidal.RDF Structural

namespace Datatype

/-! ## Occurrences on structural identities -/

/-- A matching node is reached in finitely many child steps. -/
inductive Contains {α β : Type} (view : α → View α β) (atNode : β → Prop) :
    α → Prop where
  | here {x} : atNode (view x).label → Contains view atNode x
  | child {x y} : (view x).children y → Contains view atNode y → Contains view atNode x

/-- A range can use a datatype directly, as a base of a restriction,
or in a literal, including the constraining value of a facet. -/
def rangeLabel (d : WfIri) : RangeHead → Prop
  | .datatype t => d = t
  | .oneOf literals => ∃ l, literals l ∧ d = l.1.1
  | .restriction t facets => d = t ∨ ∃ p, facets p ∧ d = p.2.1.1
  | .intersection | .union | .complement => False

def inRange (r : RangeId) (d : WfIri) : Prop :=
  Contains (Arity.node rangeView) (rangeLabel d) r

theorem inRange_datatype {d t : WfIri} :
    inRange (rangeId (.datatype t)) d ↔ d = t := by
  constructor
  · intro h
    cases h with
    | here e => exact e
    | child mem _ => obtain ⟨_, absurd, _⟩ := mem; exact False.elim absurd
  · intro h
    exact .here h

def classLabel (d : WfIri) : ClassHead → Prop
  | .dataSomeValuesFrom _ r | .dataAllValuesFrom _ r => inRange r d
  | .dataHasValue _ l => d = l.1.1
  | .dataMinCard _ _ o | .dataMaxCard _ _ o | .dataExactCard _ _ o =>
      ∃ r ∈ o, inRange r d
  | .cls _ | .intersection | .union | .complement | .oneOf _
  | .someValuesFrom _ | .allValuesFrom _ | .hasValue .. | .hasSelf _
  | .minCard .. | .maxCard .. | .exactCard .. => False

def inClass (c : ClassId) (d : WfIri) : Prop :=
  Contains (Arity.node classView) (classLabel d) c

/-- The IRI of an annotation value is not a datatype occurrence. Only
the datatype of a literal in this position contributes. -/
def inValue (v : ValueId) (d : WfIri) : Prop :=
  match v with
  | .lit l => d = l.1.1
  | .iri _ | .anon _ => False

def inAnnotation (a : AnnotationId) (d : WfIri) : Prop :=
  Contains (Arity.node annotationView) (fun p => inValue p.2 d) a

def annotations : AxiomId → Annotations
  | .declaration a .. | .subClassOf a .. | .equivalentClasses a ..
  | .disjointClasses a .. | .disjointUnion a .. | .subObjectPropertyOf a ..
  | .equivalentObjectProperties a .. | .disjointObjectProperties a ..
  | .inverseObjectProperties a .. | .objectPropertyDomain a ..
  | .objectPropertyRange a .. | .objectPropertyCharacteristic a ..
  | .subDataPropertyOf a .. | .equivalentDataProperties a ..
  | .disjointDataProperties a .. | .dataPropertyDomain a .. | .dataPropertyRange a ..
  | .functionalDataProperty a .. | .datatypeDefinition a .. | .hasKey a ..
  | .sameIndividual a .. | .differentIndividuals a .. | .classAssertion a ..
  | .objectPropertyAssertion a .. | .negativeObjectPropertyAssertion a ..
  | .dataPropertyAssertion a .. | .negativeDataPropertyAssertion a ..
  | .annotationAssertion a .. | .subAnnotationPropertyOf a ..
  | .annotationPropertyDomain a .. | .annotationPropertyRange a .. => a

/-- §11.2 uses the structural type of the occurrence. Punning never
turns a class or property position into a datatype position. -/
def inBody (a : AxiomId) (d : WfIri) : Prop :=
  match a with
  | .declaration _ k i => k = .datatype ∧ d = i
  | .subClassOf _ c e => inClass c d ∨ inClass e d
  | .equivalentClasses _ s | .disjointClasses _ s | .disjointUnion _ _ s =>
      ∃ c, s c ∧ inClass c d
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c
  | .dataPropertyDomain _ _ c | .hasKey _ c _ _ | .classAssertion _ c _ => inClass c d
  | .dataPropertyRange _ _ r => inRange r d
  | .datatypeDefinition _ t r => d = t ∨ inRange r d
  | .dataPropertyAssertion _ _ _ l | .negativeDataPropertyAssertion _ _ _ l => d = l.1.1
  | .annotationAssertion _ _ _ v => inValue v d
  | .subObjectPropertyOf .. | .equivalentObjectProperties .. | .disjointObjectProperties ..
  | .inverseObjectProperties .. | .objectPropertyCharacteristic .. | .subDataPropertyOf ..
  | .equivalentDataProperties .. | .disjointDataProperties .. | .functionalDataProperty ..
  | .sameIndividual .. | .differentIndividuals .. | .objectPropertyAssertion ..
  | .negativeObjectPropertyAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => False

def inAxiom (a : AxiomId) (d : WfIri) : Prop :=
  inBody a d ∨ ∃ ann, annotations a ann ∧ inAnnotation ann d

def occurs (ax : AxiomId → Prop) (d : WfIri) : Prop :=
  ∃ a, ax a ∧ inAxiom a d

/-! ## Unique definitions -/

/-- Compare whole axiom identities. Even definitions with the same
right-hand side may differ in their annotations. -/
def defines (ax : AxiomId → Prop) (d : WfIri) (a : AxiomId) : Prop :=
  ax a ∧ ∃ ns r, a = .datatypeDefinition ns d r

/-- Require zero definitions for either kind of built-in. Testing
only for the absence of a unique definition would admit two. -/
def Classified (standard : WfIri → Prop) (ax : AxiomId → Prop) (d : WfIri) : Prop :=
  (d = DS.rdfsLiteral ∧ ¬ standard d ∧ ∀ a, ¬ defines ax d a) ∨
  (d ≠ DS.rdfsLiteral ∧ standard d ∧ ∀ a, ¬ defines ax d a) ∨
  (d ≠ DS.rdfsLiteral ∧ ¬ standard d ∧
    ∃ a, defines ax d a ∧ ∀ b, defines ax d b → b = a)

/-! ## Strict partial order -/

/-- Only occurrences in the defining range induce dependencies.
An annotation on the definition contributes to Ax, but not to DR. -/
def dependency (ax : AxiomId → Prop) (lower upper : WfIri) : Prop :=
  ∃ ns r, ax (.datatypeDefinition ns upper r) ∧ inRange r lower

/-- The order relates datatypes occurring in Ax. The final clause
requires each reference in a definition to be strictly smaller.
No comparison is required between independent datatypes. -/
def Ordered (ax : AxiomId → Prop) : Prop :=
  ∃ lt : WfIri → WfIri → Prop,
    (∀ x y, lt x y → occurs ax x ∧ occurs ax y) ∧
    (∀ x, ¬ lt x x) ∧
    (∀ x y z, lt x y → lt y z → lt x z) ∧
    ∀ x y, dependency ax x y → lt x y

/-- Positive transitive closure, with at least one dependency edge. -/
inductive Path (ax : AxiomId → Prop) : WfIri → WfIri → Prop where
  | edge {x y} : dependency ax x y → Path ax x y
  | trans {x y z} : Path ax x y → Path ax y z → Path ax x z

variable {ax : AxiomId → Prop} {d x y : WfIri} {a : AxiomId}

theorem defines.occurs (h : defines ax d a) : Datatype.occurs ax d := by
  obtain ⟨ha, ns, r, rfl⟩ := h
  exact ⟨_, ha, .inl (.inl rfl)⟩

theorem Path.endpoints (h : Path ax x y) : occurs ax x ∧ occurs ax y := by
  induction h with
  | edge e =>
    obtain ⟨ns, r, hax, hr⟩ := e
    exact ⟨⟨_, hax, .inl (.inr hr)⟩, _, hax, .inl (.inl rfl)⟩
  | trans _ _ ih jk => exact ⟨ih.1, jk.2⟩

/-- An order exists exactly when no finite cycle exists. This also
covers an infinite set of axioms without imposing well-foundedness. -/
theorem ordered_iff_acyclic : Ordered ax ↔ ∀ d, ¬ Path ax d d := by
  constructor
  · rintro ⟨lt, _, irrefl, trans, extendsDep⟩ d cycle
    have le {x y} (h : Path ax x y) : lt x y := by
      induction h with
      | edge e => exact extendsDep _ _ e
      | trans _ _ l r => exact trans _ _ _ l r
    exact irrefl d (le cycle)
  · intro acyclic
    exact ⟨Path ax, fun _ _ h => h.endpoints, acyclic,
      fun _ _ _ h k => .trans h k, fun _ _ h => .edge h⟩

/-- A sufficient certificate for the order condition. There is
no requirement to produce natural-number ranks for arbitrary Ax. -/
theorem ordered_of_rank (rank : WfIri → Nat)
    (smaller : ∀ i j, dependency ax i j → rank i < rank j) : Ordered ax := by
  apply ordered_iff_acyclic.mpr
  have strict {i j} (p : Path ax i j) : rank i < rank j := by
    induction p with
    | edge h => exact smaller _ _ h
    | trans _ _ a b => exact Nat.lt_trans a b
  exact fun i p => Nat.lt_irrefl _ (strict p)

end Datatype

open Datatype

/-- §11.2, both conditions under Restrictions on Datatypes. -/
def Datatypes (standard : WfIri → Prop) (ax : AxiomId → Prop) : Prop :=
  (∀ d, occurs ax d → Classified standard ax d) ∧ Ordered ax

variable {standard : WfIri → Prop} {ax : AxiomId → Prop} {d : WfIri} {a b : AxiomId}

theorem Datatypes.acyclic (h : Datatypes standard ax) (d : WfIri) : ¬ Path ax d d :=
  ordered_iff_acyclic.mp h.2 d

theorem Datatypes.custom (h : Datatypes standard ax) (ha : defines ax d a) :
    d ≠ DS.rdfsLiteral ∧ ¬ standard d := by
  rcases h.1 d ha.occurs with ⟨_, _, no⟩ | ⟨_, _, no⟩ | ⟨ne, ns, _⟩
  · exact False.elim (no _ ha)
  · exact False.elim (no _ ha)
  · exact ⟨ne, ns⟩

theorem Datatypes.unique (h : Datatypes standard ax)
    (ha : defines ax d a) (hb : defines ax d b) : a = b := by
  rcases h.1 d ha.occurs with ⟨_, _, no⟩ | ⟨_, _, no⟩ | ⟨_, _, _, _, unique⟩
  · exact False.elim (no _ ha)
  · exact False.elim (no _ ha)
  · exact (unique _ ha).trans (unique _ hb).symm

theorem Datatypes.required (h : Datatypes standard ax)
    (hd : occurs ax d) (ne : d ≠ DS.rdfsLiteral) (ns : ¬ standard d) :
    ∃ a, defines ax d a := by
  rcases h.1 d hd with ⟨e, _⟩ | ⟨_, s, _⟩ | ⟨_, _, a, defn, _⟩
  · exact False.elim (ne e)
  · exact False.elim (ns s)
  · exact ⟨a, defn⟩

#print axioms Datatype.ordered_iff_acyclic
#print axioms Datatype.ordered_of_rank
#print axioms Datatypes.acyclic
#print axioms Datatypes.custom
#print axioms Datatypes.unique
#print axioms Datatypes.required

end L4Factoidal.OWL.Struct.DL
