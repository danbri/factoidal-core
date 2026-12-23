/-
Compare both normative forms of New-Feature-Rational-002 and -003
with the inputs of the Lean proofs. The catalogue selects the cases
in this regression only. The joint replay receives just the graphs.
-/
import Harness.OwlStructuralInputs
import L4Factoidal.OWL.AxiomAlignment
import L4Factoidal.RDF.FiniteGraphEquality
import L4Factoidal.OWL.CheckedSelection
import L4Factoidal.OWL.MappingFirstDLCheck
import L4Factoidal.OWL.RdfBased.OpenEnumerationTests
import L4Factoidal.OWL.RationalComparisonTests
import L4Factoidal.OWL.RdfBased.RationalListTests

namespace OwlRationalReview
open L4Factoidal.RDF L4Factoidal.OWL RdfBased.RationalPremises
open RationalComparison.Tests CheckedStructure

/-- Agreement.
Says: a successful axiom-set comparison transfers the proof to
the written axiom set of the reader result.
Does not say: the parser recognises exactly the Functional Syntax grammar. -/
theorem aligned {V : Type} {D : DS.DatatypeMap V} {f : DS.Numeric.RealValue → V}
    (agree : DS.Numeric.Agrees D f) (v : DS.Vocabulary D) (e : Example)
    {o : Struct.Ontology} (same : AxiomAlignment.check o (functional e) = .sameAxioms) :
    DS.Satisfiable v o.written.axioms ↔ e = .third := by
  have ok : (AxiomAlignment.check o (functional e)).accepts = true := by rw [same]; rfl
  exact (AxiomAlignment.consistency v ok).trans (direct agree v e).1

#print axioms aligned

private def inspect (e : Example) (c : OwlProbe.Case) : Except String Unit := do
  let expected := e == .third
  let task := if expected then "ConsistencyTest" else "InconsistencyTest"
  unless c.types.contains task && c.status.contains "Approved" &&
      c.normSyntax.contains "FUNCTIONAL" && c.normSyntax.contains "RDFXML" &&
      c.species.contains "DL" && c.species.contains "FULL" && c.imports.isEmpty &&
      c.semantics.contains "DIRECT" && c.semantics.contains "RDF-BASED" do
    throw "unexpected metadata"
  let some text := c.fsPremiseText | throw "missing Functional Syntax"
  let doc := OwlStructuralInputs.readFunctional text
  let some s := doc.source | throw "missing Functional Syntax reading"
  let cfg : Config := {}
  unless DataEnumerationDL.check s.logical && doc.prefix == "tolerant" &&
      (cfg.ask doc.source none).answer == some expected &&
      AxiomAlignment.check s.logical (functional e) == .sameAxioms do
    throw "unexpected Functional Syntax reading or answer"
  let some xml := c.premise | throw "missing RDF/XML"
  let xs ← OwlProbe.parseDoc "premise" c.iri xml
  for ys in [xs,xs.reverse,xs ++ xs] do
    let graph := FiniteGraph.ofList ys
    unless graph == .ofList (premise e) do
      throw "original RDF graph differs from the proof input"
    unless RdfBased.OpenEnumeration.checkGraph graph do throw "missing original RDF-Based model"
    for reading in [Mapping.FirstReading.iriOrBlank,.anyObject] do
      if (Mapping.FirstCheck.read reading ys).isSome then throw "unexpected original mapping"
    -- Only the control changes the rest object. No score uses this graph.
    let patched := ys.map fun t =>
      if t.p == RL.rdfRest && t.o == .iri terminator then {t with o := .iri RL.rdfNil} else t
    let control := FiniteGraph.ofList patched
    unless control == .ofList (premise e RL.rdfNil) && control != graph do
      throw "unexpected control graph"
    if RdfBased.OpenEnumeration.checkGraph control then throw "open model accepted rdf:nil control"
    for reading in [Mapping.FirstReading.iriOrBlank,.anyObject] do
      let some o := Mapping.FirstCheck.read reading patched | throw "unreadable control"
      unless DataEnumerationDL.check o && AxiomAlignment.check o (functional e) == .sameAxioms do
        throw "control axiom set differs from the Functional Syntax"

def replay : IO Unit := do
  let some cat ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "missing OWL catalogue")
  for (e,id) in [(Example.half,"New-Feature-Rational-002"),(.third,"New-Feature-Rational-003")] do
    let [c] := cat.cases.filter (·.id == id) | throw (IO.userError s!"missing or duplicate {id}")
    match inspect e c with
    | .ok _ => IO.println s!"RATIONAL {id} checked both normative inputs and the separate rdf:nil control"
    | .error why => throw (IO.userError s!"{id} {why}")

#eval replay
end OwlRationalReview
