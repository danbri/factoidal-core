/-
Replay a disputed Direct Semantics expectation in the pinned export.
Keep this outside the pass counts. Theorems in NominalWitnessTests
concern structural axioms. The comparison below exercises the actual
reader on the supplied bytes without assuming a verified parser.
-/
import Harness.OwlProbe
import L4Factoidal.OWL.NominalWitnessTests
import L4Factoidal.OWL.StructuralComparison
import L4Factoidal.OWL.MappingChecked

namespace OwlDirectModelReview
open L4Factoidal.RDF L4Factoidal.OWL Struct Struct.Structural NominalWitness.Tests

/-- Independent of a particular fixture or label. A successful graph
read and a successful model check concern the same written axioms. -/
theorem mapped_model {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (names : List WfIri) (fetch : WfIri → Option GraphDen)
    {g : FiniteGraph} {o : Ontology}
    (mapped : Mapping.Checked.readGraph g = some o)
    (verified : NominalWitness.check names o.axioms = true) :
    Mapping.Maps fetch g.denote (Mapping.ofDeclarations []) (o.denote axiomId annotationId) ∧
      DS.Satisfiable v o.written.axioms :=
  ⟨Mapping.Checked.readGraph_sound mapped fetch, NominalWitness.sound v names verified⟩

#print axioms mapped_model

/-- Compare the unannotated forms used here. Unsupported constructors
must fail the comparison. Equivalences may be written in either order. -/
private def same : Axiom → Axiom → Bool
  | .declaration [] k i, .declaration [] l j => k == l && i == j
  | .objectPropertyCharacteristic [] k (.prop p), .objectPropertyCharacteristic [] l (.prop q) =>
      k == l && p == q
  | .inverseObjectProperties [] (.prop p) (.prop q),
    .inverseObjectProperties [] (.prop r) (.prop s) => p == r && q == s
  | .objectPropertyDomain [] (.prop p) c, .objectPropertyDomain [] (.prop q) d
  | .objectPropertyRange [] (.prop p) c, .objectPropertyRange [] (.prop q) d =>
      p == q && sameClass c d
  | .equivalentClasses [] [a,b], .equivalentClasses [] [c,d] =>
      (sameClass a c && sameClass b d) || (sameClass a d && sameClass b c)
  | .classAssertion [] c (.named i), .classAssertion [] d (.named j) =>
      i == j && sameClass c d
  | _, _ => false

private def sameAxioms (xs ys : List Axiom) : Bool :=
  xs.all (fun x => ys.any (same x)) && ys.all (fun y => xs.any (same y))

private def checkResult (o : Ontology) : IO Unit := do
  unless sameAxioms o.axioms premise do
    throw (IO.userError "909 mapped axioms differ from the structural proof")
  unless NominalWitness.check [onlyD] o.axioms do
    throw (IO.userError "909 model check failed on mapped axioms")

private def checkMapping (g : Graph) : IO Unit := do
  let .ok previous := FromRdf.ontologyOfGraph g | throw (IO.userError "909 legacy mapping failed")
  checkResult previous
  let some o := Mapping.Checked.readGraph (.ofList g) |
    throw (IO.userError "909 checked mapping failed")
  checkResult o

def replay : IO Unit := do
  let some cat ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf" |
    throw (IO.userError "Missing OWL catalogue")
  let [c] := cat.cases.filter (·.id == "WebOnt-description-logic-909") |
    throw (IO.userError "Missing or duplicate 909 case")
  unless c.types.contains "InconsistencyTest" && c.semantics.contains "DIRECT" &&
      c.species.contains "DL" && c.normSyntax.contains "RDFXML" && c.imports.isEmpty do
    throw (IO.userError "Revisit the 909 scope and original label")
  let some text := c.premise | throw (IO.userError "Missing 909 premise")
  let .ok g := OwlProbe.parseDoc "909 premise" c.iri text |
    throw (IO.userError "909 RDF/XML parse failed")
  let triples := g.eraseDups
  unless triples.length == 65 && !triples.any (·.p == OwlProbe.owlImports) do
    throw (IO.userError "Revisit the 909 source graph")
  checkMapping g
  checkMapping triples.reverse
  checkMapping (g ++ g)
  IO.println s!"DISPUTED {c.id} [DIRECT]: label inconsistent, singleton model on {premise.length} distinct structural axioms"

#eval replay

end OwlDirectModelReview
