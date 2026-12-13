/-
Keep the independent definitions readable without importing an evaluator,
parser, closure algorithm, validation procedure or refinement proof.
Inspect Lean's resolved module graph so an indirect dependency also fails
the check. This is a review gate for dependencies, not a proof of fidelity.
-/
import Lean.Elab.Command
import L4Factoidal.RDF.Interpolation
import L4Factoidal.RDF.Spec11
import L4Factoidal.RDF.Spec12Regimes
import L4Factoidal.RDF.Spec12Interpolation
import L4Factoidal.OWL.RLCollection
import L4Factoidal.OWL.Conformance
import L4Factoidal.SHACL.PathSpec
import L4Factoidal.SPARQL.BagSpec
import L4Factoidal.SPARQL.BgpSpec
import L4Factoidal.SHACL.InstanceSpec

open Lean in
run_cmd do
  let allowed : List Name := [
    `L4Factoidal.RDF.XmlCanon, `L4Factoidal.RDF.Core, `L4Factoidal.RDF.GraphDenotation,
    `L4Factoidal.RDF.Instance, `L4Factoidal.RDF.Interpolation, `L4Factoidal.RDF.Interpretation,
    `L4Factoidal.RDF.ContainerMembership, `L4Factoidal.RDF.VocabularyAxioms,
    `L4Factoidal.RDFS.Vocabulary,
    `L4Factoidal.RDF.Spec12, `L4Factoidal.RDF.Spec12Facts,
    `L4Factoidal.RDF.Spec12Typing, `L4Factoidal.RDF.Spec12Regimes,
    `L4Factoidal.RDF.Spec12Interpolation,
    `L4Factoidal.OWL.Vocabulary, `L4Factoidal.OWL.RLCollection,
    `L4Factoidal.OWL.Conformance,
    `L4Factoidal.SHACL.PathSyntax, `L4Factoidal.SHACL.PathSpec,
    `L4Factoidal.SPARQL.BagSpec,
    `L4Factoidal.RDF.Spec11, `L4Factoidal.SPARQL.AlgebraSpec,
    `L4Factoidal.SPARQL.BgpSpec, `L4Factoidal.SHACL.Vocabulary,
    `L4Factoidal.SHACL.InstanceSpec]
  for mod in (← getEnv).header.moduleNames do
    if `L4Factoidal |>.isPrefixOf mod then
      unless allowed.contains mod do
        throwError "Unexpected import in independent semantics: {mod}"
