/-
OWL 2 Profiles, Second Edition, §§3.2 and 6.2.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#OWL_2_QL

Agreement of the executable QL axiom checks with the independent
grammar. This result concerns the local written axiom set alone.
-/
import L4Factoidal.OWL.ProfileQL
import L4Factoidal.OWL.ProfileVocabulary
import L4Factoidal.OWL.Profiles

namespace L4Factoidal.OWL.Profiles
open L4Factoidal.RDF Struct

/-- The declaration condition is exactly the §3.2.1 exclusion list
plus the restriction to the 2012 RDF vocabulary. -/
theorem QL.declaration_iff_allowed (i : WfIri) :
    QL.Declaration .datatype i ↔ NotLaterRdfDatatype i ∧ ¬ QL.Prohibited i.val := by
  rw [QL.Declaration, QL.prohibited_iff]
  grind

theorem qlDeclaration_iff (k : EntityKind) (i : WfIri) :
    declarationOk qlDatatypes [] k i = true ↔ QL.Declaration k i := by
  cases k <;> simp [declarationOk, dtOk, QL.Declaration, notLaterRdfDatatype_iff, qlDatatypes]
  grind

private theorem characteristic_iff (ch : ObjPropChar) :
    (ch == .reflexive || ch == .symmetric || ch == .asymmetric) = true ↔ QL.Characteristic ch := by
  simp [QL.Characteristic, or_assoc]

section
attribute [local simp] qlDeclaration_iff notLaterRdfDatatype_iff qlSub_iff qlSuper_iff
  drOk_iff litOk_iff isNamed_iff isClass_iff List.all_eq_true

/-- Both directions, including built-in properties, individual positions,
data ranges, and the grammatical lower bounds on repeated operands. -/
theorem qlAxiom_iff (a : Axiom) : qlAxiom a = true ↔ QL.AxiomOk a := by
  constructor
  · intro h
    cases a with
    | declaration => exact .declaration ((qlDeclaration_iff _ _).mp h)
    | subClassOf => simp [qlAxiom] at h; exact .subClassOf h.1 h.2
    | equivalentClasses => simp [qlAxiom] at h; exact .equivalentClasses h.1 h.2
    | disjointClasses => simp [qlAxiom] at h; exact .disjointClasses h.1 h.2
    | subObjectPropertyOf _ sub _ =>
      cases sub with
      | single => exact .subObjectPropertyOf
      | chain => contradiction
    | equivalentObjectProperties => exact .equivalentObjectProperties (of_decide_eq_true h)
    | disjointObjectProperties => exact .disjointObjectProperties (of_decide_eq_true h)
    | inverseObjectProperties => exact .inverseObjectProperties
    | objectPropertyDomain => exact .objectPropertyDomain ((qlSuper_iff _).mp h)
    | objectPropertyRange => exact .objectPropertyRange ((qlSuper_iff _).mp h)
    | objectPropertyCharacteristic =>
      exact .objectPropertyCharacteristic ((characteristic_iff _).mp h)
    | subDataPropertyOf => exact .subDataPropertyOf
    | equivalentDataProperties => exact .equivalentDataProperties (of_decide_eq_true h)
    | disjointDataProperties => exact .disjointDataProperties (of_decide_eq_true h)
    | dataPropertyDomain => exact .dataPropertyDomain ((qlSuper_iff _).mp h)
    | dataPropertyRange => exact .dataPropertyRange (by simpa [qlAxiom] using h)
    | datatypeDefinition => simp [qlAxiom] at h; exact .datatypeDefinition h.1 h.2
    | differentIndividuals => simp [qlAxiom] at h; exact .differentIndividuals h.1 h.2
    | classAssertion => simp [qlAxiom] at h; exact .classAssertion h.1 h.2
    | objectPropertyAssertion => simp [qlAxiom] at h; exact .objectPropertyAssertion h.1 h.2
    | dataPropertyAssertion => simp [qlAxiom] at h; exact .dataPropertyAssertion h.1 h.2
    | annotationAssertion => exact .annotationAssertion
    | subAnnotationPropertyOf => exact .subAnnotationPropertyOf
    | annotationPropertyDomain => exact .annotationPropertyDomain
    | annotationPropertyRange => exact .annotationPropertyRange
    | disjointUnion | functionalDataProperty | hasKey | sameIndividual
    | negativeObjectPropertyAssertion | negativeDataPropertyAssertion => contradiction
  · intro h
    cases h <;> simp_all [qlAxiom, QL.Characteristic, or_assoc]

end

theorem qlAxiomSet_iff (xs : List Axiom) :
    xs.all qlAxiom = true ↔ QL.AxiomSet (fun a => a ∈ xs) := by
  simp only [QL.AxiomSet, List.all_eq_true, qlAxiom_iff]

theorem inQL_iff (o : Ontology) : inQL o = true ↔ ∀ a ∈ o.axioms, QL.AxiomOk a := by
  simp [inQL, List.all_eq_true, qlAxiom_iff]

def QL.Axioms (o : Ontology) : Prop := QL.AxiomSet o.written.axioms

theorem inQL_iff_axioms (o : Ontology) : inQL o = true ↔ QL.Axioms o := inQL_iff o

/-- Permuting or repeating whole axioms cannot affect the answer. The
arity of an operand group inside an axiom still concerns its syntax. -/
theorem inQL_congr {o p : Ontology} (same : o.written.axioms = p.written.axioms) :
    inQL o = inQL p := by
  apply Bool.eq_iff_iff.mpr
  rw [inQL_iff_axioms, inQL_iff_axioms, QL.Axioms, QL.Axioms, same]

#print axioms QL.declaration_iff_allowed
#print axioms qlDeclaration_iff
#print axioms qlAxiom_iff
#print axioms qlAxiomSet_iff
#print axioms inQL_iff
#print axioms inQL_iff_axioms
#print axioms inQL_congr

end L4Factoidal.OWL.Profiles
