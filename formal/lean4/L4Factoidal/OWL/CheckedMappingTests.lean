/-
Direct checker controls for OWL 2 Conformance §§2.2.1 and 3.1.2.
The graph fixtures supply finite sets at the retrieval boundary.
The XML controls exercise only the property syntax diagnostic.
-/
import L4Factoidal.OWL.CheckedMappingResponse

namespace L4Factoidal.OWL.CheckedStructure.MappingTests
open L4Factoidal.RDF Mapping Profiles.Identification

/-- Role selection.
Says: Changing observations at unused roles preserves the entire report.
Does not say: Two different tasks use the same documents. -/
theorem inspect_congr (cfg : Config) (t : Conformance.Task) {a b : Purpose → Observation}
    (same : ∀ role, t.uses role → a role = b role) :
    cfg.inspect t a = cfg.inspect t b := by
  unfold Config.inspect
  rw [same .premise (.inl rfl)]
  cases g : t.goal with
  | none => rfl
  | some role => simp only [Option.map_some,same role (.inr g)]

private def root : WfIri := ⟨"urn:test:doc",rfl⟩
private def child : WfIri := ⟨"urn:test:more",rfl⟩
private def header (i : WfIri) := typeTriple (.iri i) owlOntology
private def files (docs : FirstCheck.Documents) : Material :=
  .graphs ⟨root,⟨some,FirstCheck.fetch docs⟩,docs,rfl⟩
private def good := files [(root,.ofList [header root])]
private def empty := files [(root,.ofList [])]
private def limits : Resolve.Limits := ⟨2,1⟩

private def inputs (p q n : Material) : Purpose → Material
  | .premise => p
  | .conclusion => q
  | .nonConclusion => n
  | .input => empty

private def inspect (r : FirstReading) (t : Conformance.Task) (p q n : Material)
    (l : Resolve.Limits := limits) : MappingReport :=
  ({} : Config).inspect t (fun role => Material.observe r l (inputs p q n role))

private def reason (r : FirstReading) (m : Material) : Option TaskCheck.Obstruction :=
  match Material.observe r limits m with
  | .blocked why => some why
  | _ => none

private def both (f : FirstReading → Bool) := f .iriOrBlank && f .anyObject

-- An empty graph has no ontology header. Missing material and failed
-- retrieval do not supply that witness. Irrelevant roles can be blocked.
#guard both fun r => reason r empty == some (.mapping .missingHeader)
#guard both fun r => (inspect r .consistency good empty empty).answer none == .definite true
#guard both fun r =>
  let result := inspect r .positive good good empty
  result.answer none == .definite true && result.review == ⟨some true,some true⟩
-- A positive semantic answer refutes each of the two negative labels.
#guard both fun r =>
  let result := inspect r .negative good empty good
  result.answer none == .definite true && result.review.judge .negative == some false
#guard both fun r =>
  let result := inspect r .inconsistency good empty empty
  result.answer none == .definite true && result.review.judge .inconsistency == some false
#guard both fun r => (inspect r .positive good .missing empty).answer none == .unknown
#guard both fun r => (inspect r .negative good empty (files [])).answer none == .unknown
#guard both fun r => (inspect r .negative good good empty).answer none == .error

-- One obstruction suffices even if the other document is missing.
-- Separate failures also override both definite and incomplete reviews.
#guard both fun r => (inspect r .positive .missing empty good).answer none == .error
#guard both fun r => (inspect r .negative empty good .missing).answer none == .error
#guard both fun r => (inspect r .positive good good empty).answer (some .lexicalLimit) == .error
#guard both fun r => (inspect r .negative good empty .missing).answer (some .computation) == .error

private def typed (body : String) : Material := .xml
  ("<r:RDF xmlns:r='http://www.w3.org/1999/02/22-rdf-syntax-ns#' xmlns='urn:test:'>" ++
   "<r:Description><p r:datatype='urn:t'>" ++ body ++ "</p></r:Description></r:RDF>")

#guard both fun r => reason r (typed "<q/>") == some .syntax
#guard both fun r => (inspect r .positive good (typed "<q/>") good).answer none == .error
#guard both fun r => (inspect r .positive good (typed "text") good).answer none == .unknown
#guard both fun r => (inspect r .positive good (.xml "<broken") good).answer none == .unknown

private def importer : FiniteGraph := .ofList [header root,⟨.iri root,owlImports,.iri child⟩]
private def family := files [(root,importer),(child,.ofList [header child])]
private def ambiguous := files [(root,importer),(child,.ofList [header child,header root])]

-- Vary each traversal budget independently. Neither exhaustion nor a
-- missing import certifies the obstruction of a multiply headed import.
#guard both fun r => (inspect r .consistency family empty empty).answer none == .definite true
#guard both fun r => (inspect r .consistency family empty empty ⟨1,1⟩).answer none == .unknown
#guard both fun r => (inspect r .consistency family empty empty ⟨2,0⟩).answer none == .unknown
#guard both fun r =>
  (inspect r .consistency (files [(root,importer)]) empty empty).answer none == .unknown
#guard both fun r => reason r ambiguous == some (.mapping (.importHeader child))
#guard both fun r => (inspect r .negative good good ambiguous).answer none == .error

-- A literal rdf:first in a typed cell can exclude only one reading.
private def listDoc := files [(root,.ofList
  [typeTriple (.bnode "o") owlOntology,typeTriple (.bnode "c") rdfList,
   ⟨.bnode "c",rdfFirst,.literal (Literal.string "x")⟩,⟨.bnode "c",rdfRest,.iri rdfNil⟩])]

#guard (inspect .iriOrBlank .consistency listDoc empty empty).answer none == .error
#guard (inspect .anyObject .consistency listDoc empty empty).answer none == .unknown

#print axioms inspect_congr
end L4Factoidal.OWL.CheckedStructure.MappingTests
