/-
OWL 2 Profiles, second edition, §§2.2.1–2.2.5 and 6.1.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#OWL_2_EL

Local productions on structural axiom trees. Counts refer to written
operands, before structural equivalence identifies repeated operands.
Annotation content, DL typing, the restrictions of Structural Specification
§11 and the imposed-range condition of Profiles §2.2.6 are separate checks.
-/
import L4Factoidal.OWL.ProfileSpec

namespace L4Factoidal.OWL.Profiles.EL
open L4Factoidal.RDF Struct

/-- §2.2.1 permits all predefined classes and properties. A declaration
may introduce a fresh datatype name. The two profile lists together
cover the predefined datatype vocabulary. -/
def Declaration (k : EntityKind) (i : WfIri) : Prop :=
  match k with
  | .datatype => NotLaterRdfDatatype i ∧ (i.val ∈ elDatatypes ∨ i.val ∉ rlDatatypes)
  | _ => True

/-- §6.1 distinguishes a single object property from a chain of at
least two. All positions must contain named object properties. -/
def SubProperty : SubObjProp → Prop
  | .single p => NamedProp p
  | .chain ps => 2 ≤ ps.length ∧ ∀ p ∈ ps, NamedProp p

/-- The local axiom production uses the same class-expression grammar
on both sides of a subclass inclusion. The defined name in a datatype
definition is distinct from the datatype positions of data ranges.
Only the latter are limited to the supported list here. The definition
of a built-in datatype is separately excluded by DL §11.2. -/
inductive AxiomOk : Axiom → Prop where
  | declaration {anns k i} : Declaration k i → AxiomOk (.declaration anns k i)
  | subClassOf {anns sub sup} : CE sub → CE sup → AxiomOk (.subClassOf anns sub sup)
  | equivalentClasses {anns cs} : 2 ≤ cs.length → (∀ c ∈ cs, CE c) →
      AxiomOk (.equivalentClasses anns cs)
  | disjointClasses {anns cs} : 2 ≤ cs.length → (∀ c ∈ cs, CE c) →
      AxiomOk (.disjointClasses anns cs)
  | subObjectPropertyOf {anns sub sup} : SubProperty sub → NamedProp sup →
      AxiomOk (.subObjectPropertyOf anns sub sup)
  | equivalentObjectProperties {anns ps} : 2 ≤ ps.length → (∀ p ∈ ps, NamedProp p) →
      AxiomOk (.equivalentObjectProperties anns ps)
  | objectPropertyDomain {anns p c} : NamedProp p → CE c →
      AxiomOk (.objectPropertyDomain anns p c)
  | objectPropertyRange {anns p c} : NamedProp p → CE c →
      AxiomOk (.objectPropertyRange anns p c)
  | objectPropertyCharacteristic {anns ch p} : (ch = .reflexive ∨ ch = .transitive) →
      NamedProp p → AxiomOk (.objectPropertyCharacteristic anns ch p)
  | subDataPropertyOf {anns sub sup} : AxiomOk (.subDataPropertyOf anns sub sup)
  | equivalentDataProperties {anns ps} : 2 ≤ ps.length →
      AxiomOk (.equivalentDataProperties anns ps)
  | dataPropertyDomain {anns p c} : CE c → AxiomOk (.dataPropertyDomain anns p c)
  | dataPropertyRange {anns p r} : RangeOk (· ∈ elDatatypes) True r →
      AxiomOk (.dataPropertyRange anns p r)
  | functionalDataProperty {anns p} : AxiomOk (.functionalDataProperty anns p)
  | datatypeDefinition {anns dt r} : NotLaterRdfDatatype dt →
      RangeOk (· ∈ elDatatypes) True r → AxiomOk (.datatypeDefinition anns dt r)
  | hasKey {anns c ps ds} : CE c → (∀ p ∈ ps, NamedProp p) →
      AxiomOk (.hasKey anns c ps ds)
  | sameIndividual {anns is} : 2 ≤ is.length → (∀ i ∈ is, Named i) →
      AxiomOk (.sameIndividual anns is)
  | differentIndividuals {anns is} : 2 ≤ is.length → (∀ i ∈ is, Named i) →
      AxiomOk (.differentIndividuals anns is)
  | classAssertion {anns c i} : CE c → Named i → AxiomOk (.classAssertion anns c i)
  | objectPropertyAssertion {anns p s t} : NamedProp p → Named s → Named t →
      AxiomOk (.objectPropertyAssertion anns p s t)
  | negativeObjectPropertyAssertion {anns p s t} : NamedProp p → Named s → Named t →
      AxiomOk (.negativeObjectPropertyAssertion anns p s t)
  | dataPropertyAssertion {anns p s l} : Named s → LiteralAllowed (· ∈ elDatatypes) l →
      AxiomOk (.dataPropertyAssertion anns p s l)
  | negativeDataPropertyAssertion {anns p s l} : Named s → LiteralAllowed (· ∈ elDatatypes) l →
      AxiomOk (.negativeDataPropertyAssertion anns p s l)
  | annotationAssertion {anns p s v} : AxiomOk (.annotationAssertion anns p s v)
  | subAnnotationPropertyOf {anns sub sup} : AxiomOk (.subAnnotationPropertyOf anns sub sup)
  | annotationPropertyDomain {anns p d} : AxiomOk (.annotationPropertyDomain anns p d)
  | annotationPropertyRange {anns p r} : AxiomOk (.annotationPropertyRange anns p r)

/-- A set of written axioms satisfies the local grammar pointwise. -/
def AxiomSet (axs : Axiom → Prop) : Prop := ∀ a, axs a → AxiomOk a

theorem AxiomSet.subset {xs ys : Axiom → Prop} (h : AxiomSet ys)
    (sub : ∀ a, xs a → ys a) : AxiomSet xs :=
  fun a ha => h a (sub a ha)

theorem AxiomSet.union_iff (xs ys : Axiom → Prop) :
    AxiomSet (fun a => xs a ∨ ys a) ↔ AxiomSet xs ∧ AxiomSet ys := by
  constructor
  · exact fun h => ⟨h.subset (fun _ => Or.inl), h.subset (fun _ => Or.inr)⟩
  · exact fun h a ha => ha.elim (h.1 a) (h.2 a)

theorem characteristic_iff {anns ch p} :
    AxiomOk (.objectPropertyCharacteristic anns ch p) ↔
      (ch = .reflexive ∨ ch = .transitive) ∧ NamedProp p := by
  constructor
  · intro h
    cases h with
    | objectPropertyCharacteristic kind named => exact ⟨kind, named⟩
  · exact fun h => .objectPropertyCharacteristic h.1 h.2

theorem chain_iff {anns ps p} :
    AxiomOk (.subObjectPropertyOf anns (.chain ps) p) ↔
      (2 ≤ ps.length ∧ ∀ q ∈ ps, NamedProp q) ∧ NamedProp p := by
  constructor
  · intro h
    cases h with
    | subObjectPropertyOf sub sup => exact ⟨sub, sup⟩
  · exact fun h => .subObjectPropertyOf h.1 h.2

#print axioms AxiomSet.union_iff
#print axioms characteristic_iff
#print axioms chain_iff

end L4Factoidal.OWL.Profiles.EL
