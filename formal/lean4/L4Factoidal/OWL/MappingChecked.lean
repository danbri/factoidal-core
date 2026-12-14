/-
Sound partial reader for OWL 2 Mapping to RDF Graphs, §3.

A successful read supplies a witness of the graph relation. This client
commits to local choices, can decline ambiguous inputs and does not
establish confluence or DL eligibility. The standalone entry point
does not resolve imports. No byte parser is assumed to be correct.
-/
import L4Factoidal.RDF.FiniteGraph
import L4Factoidal.OWL.MappingFamily
import L4Factoidal.OWL.MappingPresentation
import L4Factoidal.OWL.MappingNamedCheck
import L4Factoidal.OWL.MappingListRoots
import L4Factoidal.OWL.MappingExpressionCheck
import L4Factoidal.OWL.MappingAxiomRunCheck

namespace L4Factoidal.OWL.Mapping.Checked
open L4Factoidal.RDF Struct Struct.Structural

/-- The named-subject shortcut is already a complete derivation on
success. Otherwise check the global list condition and run all phases. -/
def finish (p : Preparation) (imp : List (EntityKind × WfIri)) : Option Ontology := do
  match NamedCheck.finish p imp with
  | some o => return o
  | none =>
    if ListCheck.checkGraph p.result.rest then
      let e ← Match.runExpressions (initialMaps p.original imp) p.result.rest
      let r ← Match.extract e.maps p.result e.rest
      return NamedCheck.assemble p (r.ordinary ++ r.legacy)
    else none

theorem finish_sound {g : List Triple} {p : Preparation} {imp : List (EntityKind × WfIri)}
    {o : Ontology} (input : Input (.ofList g)) (prep : prepare g imp = some p)
    (out : finish p imp = some o) :
    Parses (.ofList g) (ofDeclarations imp) (o.denote axiomId annotationId) := by
  unfold finish at out
  cases fast : NamedCheck.finish p imp with
  | some v =>
    simp [fast] at out
    subst v
    exact NamedCheck.finish_sound input prep fast
  | none =>
    rw [fast] at out
    cases lists : ListCheck.checkGraph p.result.rest with
    | false => simp [lists] at out
    | true =>
      simp only [lists, ↓reduceIte] at out
      obtain ⟨e,_,tail⟩ := Option.bind_eq_some_iff.mp out
      obtain ⟨r,_,result⟩ := Option.bind_eq_some_iff.mp tail
      cases result
      obtain ⟨res,ready⟩ := prepare_sound prep
      have ok : (initialMaps p.original imp).valid := by
        rw [initialMaps_eq,res]
        exact ready.assignments
      have run := e.run ok
      conv at run => arg 1; rw [initialMaps_eq,res]
      let d : Derivation (.ofList g) (ofDeclarations imp) :=
        ⟨p.header.header,p.result.den,e.maps,_,_,_,_,input,ready,
          (ListCheck.checkGraph_sound lists).separate,run,r.run,r.last⟩
      refine ⟨d, ?_⟩
      have axs : (fun y => images axiomId r.ordinary y ∨ ANN.Assertion (.ofList p.original)
            p.result.den y ∨ images axiomId r.legacy y) =
          images axiomId ((r.ordinary ++ r.legacy) ++ p.result.assertions p.original) := by
        funext y
        rw [← ANN.Rows.assertions_iff]
        simp only [images,image,members,List.mem_append,or_and_right,exists_or]
        simp only [or_assoc, or_comm]
      rw [res] at axs
      exact congrArg (fun ys => OntologyDen.mk p.header.header.iri p.header.version
        p.header.header.imports (images annotationId (p.result.onNode p.header.node)) ys) axs

private def enumerate : FiniteGraph → List Triple :=
  FiniteGraph.lift Presentation.canonical Presentation.congr

private theorem denote_enumerate (g : FiniteGraph) : GraphDen.ofList (enumerate g) = g.denote := by
  induction g using FiniteGraph.induction with
  | each xs => exact Presentation.den xs

/-- Given the finite graph *after* includes and declarations of the
imports, populate one structural document. These arguments must agree
with the results for the whole document family to use `populated`. -/
def populate (g : FiniteGraph) (imp : List (EntityKind × WfIri)) : Option Ontology :=
  (prepare (enumerate g) imp).bind (finish · imp)

theorem populate_sound {g : FiniteGraph} {imp : List (EntityKind × WfIri)} {o : Ontology}
    (input : Input g.denote) (ok : populate g imp = some o) :
    Parses g.denote (ofDeclarations imp) (o.denote axiomId annotationId) := by
  obtain ⟨p,prep,out⟩ := Option.bind_eq_some_iff.mp ok
  rw [← denote_enumerate] at input ⊢
  exact finish_sound input prep out

/-- Each reachable document must have independently succeeded with
exactly its CP 3.1 declaration set. The premise includes retrieval
and include processing. The reader performs neither network I/O nor
an assumed empty import closure. -/
theorem populated {Id : Type} {F : Index Id} {fetch : WfIri → Option GraphDen}
    {start : WfIri} {root : Id} {docs : Id → Ontology}
    (analyzed : F.Analyzed fetch start root)
    (success : ∀ o, Imports.Closure F.edge root o →
      ∃ g imp, FiniteGraph.denote g = F.expanded o ∧ ofDeclarations imp = F.imported o ∧
        populate g imp = some (docs o)) :
    F.Populated fetch start root (fun o => (docs o).denote axiomId annotationId) := by
  refine ⟨analyzed,fun o path => ?_⟩
  obtain ⟨g,imp,eq,scope,ok⟩ := success o path
  rw [← eq, ← scope]
  exact populate_sound (by rw [eq]; exact (analyzed.document _ path).2.2.1) ok

private def execute (g : List Triple) : Option Ontology :=
  if NamedCheck.standalone g then (prepare g []).bind (finish · []) else none

private theorem execute_sound {g : List Triple} {o : Ontology} (h : execute g = some o)
    (fetch : WfIri → Option GraphDen) :
    Maps fetch (.ofList g) (ofDeclarations []) (o.denote axiomId annotationId) := by
  unfold execute at h
  split at h
  · rename_i ok
    obtain ⟨p,prepared,done⟩ := Option.bind_eq_some_iff.mp h
    apply NamedCheck.standalone_maps ok fetch
    exact finish_sound (NamedCheck.standalone_input ok) prepared done
  · contradiction

/-- The executable reader takes a finite set. The sorting convention
is local to this client and does not prescribe a W3C parsing order. -/
def readGraph (g : FiniteGraph) : Option Ontology := execute (enumerate g)

theorem readGraph_sound {g : FiniteGraph} {o : Ontology} (h : readGraph g = some o)
    (fetch : WfIri → Option GraphDen) :
    Maps fetch g.denote (ofDeclarations []) (o.denote axiomId annotationId) := by
  rw [← denote_enumerate]
  exact execute_sound h fetch

/-- Adapter for parsers that enumerate the input triples. -/
def read (xs : List Triple) := readGraph (.ofList xs)

theorem read_congr {xs ys : List Triple} (same : GraphDen.ofList xs = .ofList ys) :
    read xs = read ys := congrArg readGraph (FiniteGraph.ext same)

theorem read_sound {g : List Triple} {o : Ontology} (h : read g = some o)
    (fetch : WfIri → Option GraphDen) :
    Maps fetch (.ofList g) (ofDeclarations []) (o.denote axiomId annotationId) :=
  readGraph_sound (g := .ofList g) h fetch

#print axioms populated
#print axioms read_congr
#print axioms readGraph_sound
#print axioms finish_sound
#print axioms read_sound

end L4Factoidal.OWL.Mapping.Checked
