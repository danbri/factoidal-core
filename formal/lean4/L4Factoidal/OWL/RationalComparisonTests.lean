/-
New-Feature-Rational-002 and -003, Approved in the OWL 2 catalogue.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Check the given sets of axioms under both Direct Semantics editions
and the original RDF graphs under both Table 5 readings. These are
independent tests. Neither supplies the other input's semantics.
-/
import L4Factoidal.OWL.DirectEnumerationPair
import L4Factoidal.OWL.MappingOpenList
import L4Factoidal.OWL.MappingFirstDLCheck
import L4Factoidal.OWL.ProfileEL
import L4Factoidal.OWL.ProfileQL
import L4Factoidal.OWL.ProfileMinimum
import L4Factoidal.OWL.NumericCode
import L4Factoidal.OWL.RdfBased.RationalPremises
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.RationalComparison.Tests
open L4Factoidal.RDF RdfBased.RationalPremises

/-- The literal order here is the written order in the Functional Syntax. -/
def functional (e : Example) : Struct.Ontology where
  axioms := [
    .declaration [] .dataProperty dp,
    .classAssertion [] (.dataAllValuesFrom [dp] (.oneOf [left e,right e])) (.named individual),
    .classAssertion [] (.dataMinCard 2 dp none) (.named individual)]

theorem theory (e : Example) : (functional e).written.axioms =
    DS.EnumerationPair.theory dp individual (left e) (right e) := by
  funext f
  simp [Struct.Ontology.written,functional,DS.EnumerationPair.theory]

private def decimal : Example → Rat
  | .half => mkRat 1 2
  | .third => mkRat 3333333333333333 10000000000000000

private def rational : Example → Rat
  | .half => mkRat 1 2
  | .third => mkRat 1 3

/-- Characterisation.
Says: the submitted axioms are satisfiable for -003 and inconsistent
for -002 on any map agreeing with the real-family semantics.
Does not say: a given prefix environment or serialisation is admissible. -/
theorem direct {V : Type} {D : DS.DatatypeMap V} {f : DS.Numeric.RealValue → V}
    (agree : DS.Numeric.Agrees D f) (v : DS.Vocabulary D) (e : Example) :
    (DS.Satisfiable v (functional e).written.axioms ↔ e = .third) ∧
    (DS.FirstEdition.Satisfiable v (functional e).written.axioms ↔ e = .third) := by
  have h : DS.Numeric.code (left e) = some (decimal e) := by
    rw [← DS.Numeric.readCode_eq]
    cases e <;> decide +kernel
  have k : DS.Numeric.code (right e) = some (rational e) := by
    rw [← DS.Numeric.readCode_eq]
    cases e <;> decide +kernel
  have top : dp ≠ DS.topData := by decide
  have bot : dp ≠ DS.bottomData := by decide
  have inj {a b} : f (DS.Numeric.RealValue.ofRat a) = f (DS.Numeric.RealValue.ofRat b) ↔
      a = b := ⟨fun eq => DS.Numeric.RealValue.ofRat_eq.mp (agree.injective eq),
        fun eq => by rw [eq]⟩
  rw [theory,DS.EnumerationPair.satisfiable_iff v individual top bot
      (agree.value h) (agree.value k),
    DS.EnumerationPair.first_satisfiable_iff v individual top bot (agree.value h) (agree.value k)]
  simp only [ne_eq,inj]
  cases e <;> decide +kernel

section Structure
open Struct Structural DL RdfBased.JointDatatypes

/-- Structural checks.
Says: each written ontology satisfies the source and closure
conditions for OWL 2 DL under the chosen joint map.
Does not say: the prefix declarations satisfy the strict grammar. -/
theorem dl (o : Options) (e : Example) :
    SourceConditions (RdfBased.JointDatatypes.direct o) (functional e).written ∧
    ClosureConditions (image axiomId (functional e).written.axioms) := by
  have ok : DataEnumerationDL.check (functional e) = true := by cases e <;> decide +kernel
  exact (DataEnumerationDL.check_sound ok o).2

/-- Profile exclusion.
Says: the supplied minimum cardinality is outside every applicable
class assertion production in the EL, QL and RL grammars.
Does not say: no equivalent ontology exists in a profile. -/
theorem excluded (e : Example) :
    ¬ Profiles.EL.AxiomSet (functional e).written.axioms ∧
    ¬ Profiles.QL.AxiomSet (functional e).written.axioms ∧
    ¬ Profiles.RL.AxiomSet (functional e).written.axioms := by
  have hit : (functional e).written.axioms
      (.classAssertion [] (.dataMinCard 2 dp none) (.named individual)) := by
    rw [theory]
    exact .inr (.inr rfl)
  have no := Profiles.Minimum.data_excluded 2 dp none
  refine ⟨?_,?_,?_⟩ <;> intro grammar <;> cases grammar _ hit
  · exact no.1 (by assumption)
  · rename_i named _
    obtain ⟨_,impossible⟩ := named
    contradiction
  · exact no.2.2.2.2.1 (by assumption)
end Structure

open Mapping
variable (e : Example)

/-- Obstruction.
Says: no subset of either original graph can supply a mapping
sequence at the asserted enumeration head.
Does not say: every RDF interpretation lacks a semantic sequence. -/
theorem no_sequence :
    ListFailure.NoSequence (.ofList (premise e)) (.bnode "b3") := by
  have checked : ∀ t ∈ premise e, t.p = rdfRest →
      (t.s = .bnode "b3" → t.o = .bnode "b4") ∧
      (t.s = .bnode "b4" → t.o = .iri terminator) := by cases e <;> decide +kernel
  exact OpenList.no_sequence (y := "b4") (bad := terminator)
    (fun t mem => (checked _ mem rfl).1 rfl)
    (fun t mem => (checked _ mem rfl).2 rfl) (by decide)

/-- Obstruction.
Says: the full RDF/XML premise cannot be populated as a standalone
OWL 2 structural document under either Table 5 reading.
Does not say: the RDF/XML syntax is ill-formed. -/
theorem blocked {Id : Type} {d : RdfInput Id}
    (read : d.fetch d.start = some (.ofList (premise e))) (r : FirstReading) :
    r.Blocked d := by
  have checked : ∀ t ∈ premise e, t.p ≠ owlImports ∧
      t.o ≠ .iri rdfList ∧ t.s ≠ .iri rdfRest ∧ t.o ≠ .iri owlAxiom := by
    cases e <;> decide +kernel
  exact OpenList.blocked (y := "b4") (bad := terminator) r read
    (by rw [GraphDen.mem_ofList]; cases e <;> decide) (by decide)
    (fun _ _ mem => (checked _ mem).1 rfl)
    (fun _ mem => (checked _ mem).2.1 rfl)
    (fun _ _ mem => (checked _ mem).2.2.1 rfl)
    (fun _ mem => (checked _ mem).2.2.2 rfl)

#print axioms theory
#print axioms direct
#print axioms dl
#print axioms excluded
#print axioms no_sequence
#print axioms blocked
end L4Factoidal.OWL.RationalComparison.Tests
