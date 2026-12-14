/-
OWL 2 Web Ontology Language Profiles, Second Edition (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#OWL_2_QL

§§3.2 and 6.2. The local axiom productions apply to written structural
terms. Multiplicities here count written operands. Structural equivalence,
DL typing and global restrictions, imports and restrictions on annotation
contents are separate judgements.
-/
import L4Factoidal.OWL.ProfileSpec

namespace L4Factoidal.OWL.Profiles.QL
open L4Factoidal.RDF Struct

/-- §3.2.1 supports all predefined classes and properties. A datatype
declaration may introduce a fresh name. QL and RL together list the
2012 predefined datatypes, so the RL-only names are excluded here. -/
def Declaration (k : EntityKind) (i : WfIri) : Prop :=
  match k with
  | .datatype => NotLaterRdfDatatype i ∧ (i.val ∈ qlDatatypes ∨ i.val ∉ rlDatatypes)
  | .cls | .objectProperty | .dataProperty | .annotationProperty | .namedIndividual => True

/-- The ObjectPropertyAxiom productions in §§3.2.5 and 6.2 omit the
irreflexivity alternative mentioned in the §3.1 feature overview. -/
def Characteristic (ch : ObjPropChar) : Prop :=
  ch = .reflexive ∨ ch = .symmetric ∨ ch = .asymmetric

/-- Every subclass expression is admissible in a superclass position.
For the object existential, owl:Thing is itself a named class. -/
theorem Sub.toSuper {c : ClassExpr} (h : Sub c) : Super c := by
  cases h with
  | cls => exact .cls
  | someThing top =>
    obtain ⟨name, eq, _⟩ := top
    exact .someClass ⟨name, eq⟩
  | dataSome one dr => exact .dataSome one dr

/-- §§3.2.1–3.2.5. All object property expression positions allow
inverses. Both EquivalentClasses and DisjointClasses use Sub. A
DatatypeDefinition introduces a name and requires a supported range.
Restrictions on redefinition of predefined names belong to the DL
checks. The annotation productions are included without checking
their content here. -/
inductive AxiomOk : Axiom → Prop where
  | declaration {anns k i} : Declaration k i → AxiomOk (.declaration anns k i)
  | subClassOf {anns sub sup} : Sub sub → Super sup → AxiomOk (.subClassOf anns sub sup)
  | equivalentClasses {anns cs} : 2 ≤ cs.length → (∀ c ∈ cs, Sub c) →
      AxiomOk (.equivalentClasses anns cs)
  | disjointClasses {anns cs} : 2 ≤ cs.length → (∀ c ∈ cs, Sub c) →
      AxiomOk (.disjointClasses anns cs)
  | subObjectPropertyOf {anns p q} : AxiomOk (.subObjectPropertyOf anns (.single p) q)
  | equivalentObjectProperties {anns ps} : 2 ≤ ps.length →
      AxiomOk (.equivalentObjectProperties anns ps)
  | disjointObjectProperties {anns ps} : 2 ≤ ps.length →
      AxiomOk (.disjointObjectProperties anns ps)
  | inverseObjectProperties {anns p q} : AxiomOk (.inverseObjectProperties anns p q)
  | objectPropertyDomain {anns p c} : Super c → AxiomOk (.objectPropertyDomain anns p c)
  | objectPropertyRange {anns p c} : Super c → AxiomOk (.objectPropertyRange anns p c)
  | objectPropertyCharacteristic {anns ch p} : Characteristic ch →
      AxiomOk (.objectPropertyCharacteristic anns ch p)
  | subDataPropertyOf {anns p q} : AxiomOk (.subDataPropertyOf anns p q)
  | equivalentDataProperties {anns ps} : 2 ≤ ps.length → AxiomOk (.equivalentDataProperties anns ps)
  | disjointDataProperties {anns ps} : 2 ≤ ps.length → AxiomOk (.disjointDataProperties anns ps)
  | dataPropertyDomain {anns p c} : Super c → AxiomOk (.dataPropertyDomain anns p c)
  | dataPropertyRange {anns p r} : RangeOk (· ∈ qlDatatypes) False r →
      AxiomOk (.dataPropertyRange anns p r)
  | datatypeDefinition {anns dt r} : NotLaterRdfDatatype dt → RangeOk (· ∈ qlDatatypes) False r →
      AxiomOk (.datatypeDefinition anns dt r)
  | differentIndividuals {anns is} : 2 ≤ is.length → (∀ i ∈ is, Named i) →
      AxiomOk (.differentIndividuals anns is)
  | classAssertion {anns c i} : NamedClass c → Named i → AxiomOk (.classAssertion anns c i)
  | objectPropertyAssertion {anns p i j} : Named i → Named j →
      AxiomOk (.objectPropertyAssertion anns p i j)
  | dataPropertyAssertion {anns p i l} : Named i → LiteralAllowed (· ∈ qlDatatypes) l →
      AxiomOk (.dataPropertyAssertion anns p i l)
  | annotationAssertion {anns p s v} : AxiomOk (.annotationAssertion anns p s v)
  | subAnnotationPropertyOf {anns p q} : AxiomOk (.subAnnotationPropertyOf anns p q)
  | annotationPropertyDomain {anns p d} : AxiomOk (.annotationPropertyDomain anns p d)
  | annotationPropertyRange {anns p r} : AxiomOk (.annotationPropertyRange anns p r)

/-- A set of written axioms, independent of any enumeration. -/
def AxiomSet (axs : Axiom → Prop) : Prop := ∀ a, axs a → AxiomOk a

theorem AxiomSet.subset {xs ys : Axiom → Prop} (h : AxiomSet xs) (sub : ∀ a, ys a → xs a) :
    AxiomSet ys := fun a ha => h a (sub a ha)

theorem AxiomSet.union_iff (xs ys : Axiom → Prop) :
    AxiomSet (fun a => xs a ∨ ys a) ↔ AxiomSet xs ∧ AxiomSet ys :=
  ⟨fun h => ⟨h.subset (fun _ a => .inl a), h.subset (fun _ a => .inr a)⟩,
   fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

#print axioms Sub.toSuper
#print axioms AxiomSet.subset
#print axioms AxiomSet.union_iff

end L4Factoidal.OWL.Profiles.QL
