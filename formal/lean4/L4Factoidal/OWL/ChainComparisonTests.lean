/-
Two Approved positive entailments in third_party/testing/owl/all.rdf,
lines 4752–4824 and 4875–4933. These proofs start at the transcribed
sets. Harness.OwlScopedReview checks the RDF/XML reader against them.
The declared conclusion is a separate experiment.
-/
import L4Factoidal.OWL.ChainComparison
import L4Factoidal.OWL.CheckedSelection
import L4Factoidal.OWL.MappingChecked
import L4Factoidal.OWL.RdfBased.ChainCheck
import L4Factoidal.OWL.RdfBased.PropertyListModel

namespace L4Factoidal.OWL.ChainComparison.Tests
open L4Factoidal.RDF RdfBased RL CheckedStructure
open SharedRestrictionCheck (graph2004 resourceOnly)

inductive Example where
  | aunt | recursive

structure Path where
  p : WfIri
  q : WfIri
  r : WfIri
  x : WfIri
  y : WfIri
  z : WfIri

def Example.data : Example → Path
  | .aunt => ⟨⟨"http://example.org/hasAunt",rfl⟩,⟨"http://example.org/hasMother",rfl⟩,
      ⟨"http://example.org/hasSister",rfl⟩,⟨"http://example.org/Stewie",rfl⟩,
      ⟨"http://example.org/Lois",rfl⟩,⟨"http://example.org/Carol",rfl⟩⟩
  | .recursive => ⟨⟨"http://example.org/p",rfl⟩,⟨"http://example.org/p",rfl⟩,
      ⟨"http://example.org/q",rfl⟩,⟨"http://example.org/a",rfl⟩,
      ⟨"http://example.org/b",rfl⟩,⟨"http://example.org/c",rfl⟩⟩

private def header (n : String) : Triple :=
  ⟨.bnode n,rdfType,.iri VocabularyTables.owlOntology⟩
private def op (p : WfIri) : Triple := ⟨.iri p,rdfType,.iri owlObjectProperty⟩

/-- In the recursive example p and q denote the same property name.
The repeated declaration presents just one member of the graph. -/
def Path.premise (d : Path) : List Triple :=
  [header "b0",op d.q,op d.r,op d.p,
   ⟨.iri d.p,owlPropertyChainAxiom,.bnode "b1"⟩,
   ⟨.bnode "b1",rdfFirst,.iri d.q⟩,⟨.bnode "b1",rdfRest,.bnode "b2"⟩,
   ⟨.bnode "b2",rdfFirst,.iri d.r⟩,⟨.bnode "b2",rdfRest,.iri rdfNil⟩,
   ⟨.iri d.x,d.q,.iri d.y⟩,⟨.iri d.y,d.r,.iri d.z⟩]

def Path.target (d : Path) (b : BNodeId) : List Triple :=
  [header b,⟨.iri d.x,d.p,.iri d.z⟩]

/-- Representation.
Says: The two triples are the entire unmodified goal.
Does not say: The XML parser has been verified. -/
theorem exact_target (d : Path) (b : BNodeId) :
    GraphDen.ofList (d.target b) = Mapping.BareAssertion.graph b d.x d.p d.z := by
  refine GraphDen.ext fun t => ?_
  change t ∈ d.target b ↔ _
  simp [Path.target,Mapping.BareAssertion.graph,header,Mapping.typeTriple]
  <;> rfl

/-- Compare complete finite sets in both directions, allowing duplicate
declarations, changes of order and no silently skipped triples. -/
def same (xs ys : List Triple) : Bool :=
  xs.all (fun t => decide (t ∈ ys)) && ys.all (fun t => decide (t ∈ xs))

/-- Equality.
Says: The catalogue comparison accepts exactly equal sets of triples.
Does not say: Every isomorphic graph has the same blank node names. -/
theorem same_iff (xs ys : List Triple) :
    same xs ys = true ↔ GraphDen.ofList xs = GraphDen.ofList ys := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,GraphDen.ofList_eq_iff]
  exact ⟨fun ⟨f,g⟩ t => ⟨f t,g t⟩,fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩⟩

private theorem resources (d : Path) : resourceOnly d.premise = true := by rfl

def Path.source (d : Path) := graph2004 d.premise (resources d)

variable (e : Example)

/-- Predicate check.
Says: Each catalogue predicate falls outside the special mapping rows
and the implicit property declarations.
Does not say: Neither predicate is declared in its premise. -/
theorem ordinary : Mapping.BareAssertion.Ordinary e.data.p := by
  cases e <;> decide +kernel

/-- Membership.
Says: The two ordered list positions have a matching pair of edges.
Does not say: Each position requires a distinct property. -/
theorem path (d : Path) :
    ChainConclusion.Walk d.source (.bnode "b1") (.iri d.x) d.z := by
  apply ChainConclusion.Walk.step (t := .bnode "b2") (y := .iri d.y) (q := d.q)
  · exact ⟨trivial,by simp [Spec2004.Statement.project,Spec2004.Object.project,Path.premise]⟩
  · exact ⟨trivial,by simp [Spec2004.Statement.project,Spec2004.Object.project,
      ChainConclusion.resource,Path.premise]⟩
  · exact ⟨trivial,by simp [Spec2004.Statement.project,Spec2004.Object.project,
      ChainConclusion.resource,Path.premise]⟩
  apply ChainConclusion.Walk.single (q := d.r)
  all_goals exact ⟨trivial,by simp [Spec2004.Statement.project,Spec2004.Object.project,Path.premise]⟩

set_option maxHeartbeats 4000000 in
/-- Separation on the original goals.
Says: Under the specified joint datatype assumptions, the positive
test is valid in RDF-Based Semantics. Neither Table 5 interpretation
gives a standalone Direct input on exactly these triples.
Does not say: Every datatype map admits this premise model. -/
theorem original {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (reading : Spec2004.Reading) (multiple : Bool)
    (b : BNodeId) {Id : Type} {doc : Mapping.RdfInput Id}
    (read : doc.fetch doc.start = some (.ofList (e.data.target b))) :
    Rdf2004.ValidReading (JointDatatypes.rdf o AliasJoint.admitted tag reading) multiple
        .positive (· = e.data.source) (· = ChainConclusion.goal b e.data.p e.data.x e.data.z) ∧
      ∀ r : Mapping.FirstReading, r.Blocked doc := by
  have ok : PropertyListCheck.check e.data.premise = true := by cases e <;> decide +kernel
  have model := PropertyListCheck.consistent xml tag reading multiple (resources e.data) ok
  refine separation (h := .bnode "b0") model ?_ ?_ (path e.data) (ordinary e) ?_
  · exact ⟨trivial,by simp [Spec2004.Statement.project,Spec2004.Object.project,Path.premise,header,
      show Mapping.rdfType = RL.rdfType from rfl]⟩
  · exact ⟨trivial,by simp [Spec2004.Statement.project,Spec2004.Object.project,
      ChainConclusion.resource,Path.premise]⟩
  · rw [same_graph,← exact_target]
    exact read

private def source (g : List Triple) : Option Source :=
  (Mapping.Checked.read g).bind Source.standalone

/-- Controls on two separately submitted graphs. -/
def check (d : Path) (b : BNodeId) : Bool :=
  let q := d.target b
  let typed := op d.p :: q
  let cfg : Config := {}
  let ask := fun g => cfg.ask (source d.premise) (some (source g))
  ChainCheck.check d.premise q && ChainCheck.check d.premise typed &&
    (source q).isNone && ask q == {} && ask typed == ⟨some true,some true⟩

#guard check Example.aunt.data "b0"
#guard check Example.recursive.data "b0"
#guard check Example.aunt.data "fresh"
#guard check Example.recursive.data "fresh"

#print axioms exact_target
#print axioms same_iff
#print axioms resources
#print axioms ordinary
#print axioms path
#print axioms original
end L4Factoidal.OWL.ChainComparison.Tests
