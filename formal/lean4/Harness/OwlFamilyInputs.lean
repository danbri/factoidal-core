/-
Shared adapter for the pinned OWL 2 test catalogue. A standalone
document retains the original graph. An import-bearing root and
each auxiliary document have separate scopes for blank nodes.
The Table 5 comparison and the mapping reader use one retrieval.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.MappingFirstFamilyCheck
import L4Factoidal.OWL.MappingFirstTasks
import L4Factoidal.OWL.MappingResolve

namespace OwlFamilyInputs
open L4Factoidal.RDF L4Factoidal.OWL Mapping

def importsGraph (g : Graph) : Bool := g.any (·.p == Mapping.owlImports)

private def iri (s : String) : Except String WfIri :=
  if h : isIri s then .ok ⟨s,h⟩ else .error ("invalid fixture IRI " ++ s)

/-- Repeated identical catalogue records supply a single document. -/
private def auxiliary (imports : List OwlProbe.ImportDoc) (w : String) :
    Except String (WfIri × String) := do
  let records : List (String × Option String) :=
    (imports.filter (·.wrapper == w)).map (fun d => (d.ontIri,d.text))
  let [(i,some text)] := records.eraseDups | throw ("absent or ambiguous wrapper " ++ w)
  return (← iri i,text)

structure Family where
  start : WfIri
  root : FiniteGraph
  imports : FirstCheck.Documents
  unavailable : List WfIri

/-- The only access keys are the test IRI and the explicitly linked
wrappers' document IRIs. An unreadable import remains resolvable but
cannot be loaded. The reader need only visit reachable documents. -/
def prepare (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case) (g : Graph) :
    Except String Family := do
  let start ← iri c.iri
  unless importsGraph g do return ⟨start,.ofList g,[],[]⟩
  let available := (← c.imports.mapM (auxiliary imports)).eraseDups
  let names := available.map Prod.fst
  if names.contains start || names.eraseDups.length != names.length then
    throw "ambiguous document key"
  let mut loaded := []
  let mut unavailable := []
  for ((key,text), n) in available.zipIdx do
    match OwlProbe.parseDoc "import" key.val text with
    | .error _ => unavailable := key :: unavailable
    | .ok xs =>
      loaded := (key,FiniteGraph.ofList (xs.prefixBnodes s!"source{n}_")) :: loaded
  return ⟨start,.ofList (g.prefixBnodes "root_"),loaded,unavailable⟩

theorem importsGraph_congr {xs ys : Graph} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    importsGraph xs = importsGraph ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [importsGraph,List.any_eq_true,same]

/-- A wrapper on a standalone case cannot affect the supplied graph. -/
theorem standalone (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case) {g : Graph}
    (alone : importsGraph g = false) (valid : isIri c.iri = true) :
    prepare imports c g = .ok ⟨⟨c.iri,valid⟩,.ofList g,[],[]⟩ := by
  simp [prepare,iri,alone,valid]
  rfl

/-- The route, blank-node scoping and all documents supplied to the
two audits depend only on the set of triples in the parsed root. -/
theorem prepare_congr (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case)
    {xs ys : Graph} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    prepare imports c xs = prepare imports c ys := by
  have raw := FiniteGraph.ofList_eq_iff.mpr same
  have tagged : FiniteGraph.ofList (xs.prefixBnodes "root_") =
      .ofList (ys.prefixBnodes "root_") := by
    rw [FiniteGraph.ofList_eq_iff]
    intro t
    simp only [Graph.prefixBnodes,Graph.renameBnodes,List.mem_map,same]
  simp only [prepare,importsGraph_congr same,raw,tagged]

#print axioms importsGraph_congr
#print axioms standalone
#print axioms prepare_congr

namespace Family
variable (f : Family)

def documents : FirstCheck.Documents := (f.start,f.root) :: f.imports

def retrieval : Resolve.Retrieval where
  resolve := fun i =>
    if (FirstCheck.fetch f.documents i).isSome || f.unavailable.contains i then some i else none
  load := FirstCheck.fetch f.documents

def agrees := FirstCheck.agreeAt f.documents f.start

theorem fetch_eq :
    f.retrieval.fetch = HeaderFailureCheck.den (FirstCheck.fetch f.documents) := by
  funext i
  unfold Resolve.Retrieval.fetch retrieval HeaderFailureCheck.den
  cases h : FirstCheck.fetch f.documents i <;> simp [h]

/-- A successful comparison applies to the exact fetch supplied to
the family reader. The equality concerns the conditions on a checker
input and does not assert that those conditions are satisfied. -/
theorem document_eq {Id V : Type} (d : RdfInput Id) (D : DS.DatatypeMap V)
    (source : d.fetch = f.retrieval.fetch) (root : d.start = f.start)
    (ok : f.agrees = true) : FirstReading.document .anyObject d D = d.document D := by
  apply FirstCheck.document_eq d D (source.trans f.fetch_eq)
  rw [root]
  exact ok

open Profiles.Identification

/-- Transfer the same proposed axiom closures across the two readings
for every role required by this task. Agreement alone supplies neither
a successful population nor a semantic answer. -/
theorem dlTask_iff {I : Purpose → Type} {V : Type} {D : DS.DatatypeMap V}
    (v : DS.Vocabulary D) (t : Conformance.Task) (inputs : Purpose → Family)
    (docs : ∀ role, RdfInput (I role)) (O : Purpose → DS.Ontology)
    (used : ∀ role, t.uses role →
      (docs role).fetch = (inputs role).retrieval.fetch ∧
      (docs role).start = (inputs role).start ∧ (inputs role).agrees = true) :
    FirstReading.DLTask .anyObject v t docs O ↔ FirstReading.DLTask .iriOrBlank v t docs O := by
  apply FirstReading.dlTask_iff
  intro role necessary F root doc
  obtain ⟨source,start,ok⟩ := used role necessary
  rw [source,(inputs role).fetch_eq,start]
  exact FirstCheck.agreeAt_sound ok F root doc

#print axioms dlTask_iff
#print axioms fetch_eq
#print axioms document_eq
end Family
end OwlFamilyInputs
