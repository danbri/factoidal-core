/-
Replay a disputed Direct Semantics expectation in the pinned export.
Keep this outside the pass counts. Theorems in NominalWitnessTests
concern structural axioms. The comparison below exercises the actual
reader on the supplied bytes without assuming a verified parser.
-/
import Harness.OwlProbe
import L4Factoidal.OWL.NominalDL
import L4Factoidal.OWL.NominalWitnessTests
import L4Factoidal.OWL.RdfBased.InverseMaximumCheck
import L4Factoidal.OWL.AxiomAlignment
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

/-- A structural match transfers the reference results to the mapped
reading. In particular, satisfiability does not imply a nonempty extension
for every named class. No assumption about the parser enters this result. -/
theorem reference_properties {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    {o : Ontology} (same : AxiomAlignment.check o {axioms := premise} = .sameAxioms) :
    DS.Satisfiable v o.written.axioms ∧
    (∀ (Obj Data : Type) (I : DS.Interpretation v Obj Data), I.Model o.written.axioms →
      Subsingleton Obj) ∧
    ¬ DS.ClassSatisfiable v o.written.axioms (.cls finite) := by
  have ok : (AxiomAlignment.check o {axioms := premise}).accepts = true := by rw [same]; rfl
  have entails := (AxiomAlignment.equivalent v ok).1
  refine ⟨(AxiomAlignment.consistency v ok).mpr (consistent v), ?_, ?_⟩
  · exact fun U W I m => NominalWitness.Tests.singleton v I (entails U W I m)
  · rintro ⟨U,W,I,m,x,hx⟩
    exact finite_uninhabited v ⟨U,W,I,entails U W I m,x,hx⟩

#print axioms reference_properties

private def checkResult (o : Ontology) : IO Unit := do
  unless AxiomAlignment.check o {axioms := premise} == .sameAxioms do
    throw (IO.userError "909 mapped axioms differ from the structural proof")
  unless NominalWitness.check [onlyD] o.axioms do
    throw (IO.userError "909 model check failed on mapped axioms")

private def checkMapping (g : Graph) : IO Unit := do
  let .ok previous := FromRdf.ontologyOfGraph g | throw (IO.userError "909 legacy mapping failed")
  checkResult previous
  let some o := Mapping.Checked.readGraph (.ofList g) |
    throw (IO.userError "909 checked mapping failed")
  checkResult o
  unless o.iri.isNone && o.versionIri.isNone && o.imports.isEmpty && o.annotations.isEmpty &&
      NominalDL.check o.axioms do
    throw (IO.userError "909 outside the checked DL fragment or unexpected document header")
  unless RdfBased.InverseMaximumCheck.clash g do
    throw (IO.userError "909 RDF-Based inverse maximum contradiction unavailable")

def replay : IO Unit := do
  let some cat ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf" |
    throw (IO.userError "Missing OWL catalogue")
  let [c] := cat.cases.filter (·.id == "WebOnt-description-logic-909") |
    throw (IO.userError "Missing or duplicate 909 case")
  unless c.types.contains "InconsistencyTest" && c.semantics.contains "DIRECT" &&
      c.semantics.contains "RDF-BASED" && c.species.contains "DL" && c.normSyntax.contains "RDFXML" && c.imports.isEmpty do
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
  IO.println s!"MATCH {c.id} [RDF-BASED] inverse maximum contradiction at the joint map"

#eval replay

end OwlDirectModelReview
