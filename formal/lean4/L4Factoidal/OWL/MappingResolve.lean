/-
Finite OWL 2 RDF retrieval client. The caller supplies the results of
augmented retrieval and RDF parsing. An access IRI can be an alias
for a document key. Neither need be the ontology IRI in its header.
See Structural Specification §3.6 CP 1–2 and Mapping to RDF Graphs §3.1.
-/
import L4Factoidal.OWL.MappingChecked
import L4Factoidal.OWL.MappingDeclEnumeration
import L4Factoidal.OWL.MappingIncludeCheck
import L4Factoidal.OWL.MappingReach

namespace L4Factoidal.OWL.Mapping.Resolve
open L4Factoidal.RDF Struct Struct.Imports

structure Retrieval where
  resolve : WfIri → Option WfIri
  load : WfIri → Option FiniteGraph

/-- A limit on each of two different traversals. Both checks must
observe exhaustion. Zero include steps suffices for a terminal graph. -/
structure Limits where
  documents : Nat
  pairsPerDocument : Nat

inductive Failure where
  | unresolved (access : WfIri)
  | unavailable (key : WfIri)
  | input (key : WfIri)
  | includeLimit (key : WfIri)
  | header (key : WfIri)
  | documentLimit (root : WfIri)
  | population (key : WfIri)
  | sharedAnonymous
  deriving Repr, DecidableEq

def Retrieval.fetch (r : Retrieval) (i : WfIri) : Option GraphDen :=
  ((r.resolve i).bind r.load).map FiniteGraph.denote

private def enumerate := FiniteGraph.lift Presentation.canonical Presentation.congr

private theorem den (g : FiniteGraph) : GraphDen.ofList (enumerate g) = g.denote := by
  induction g using FiniteGraph.induction with
  | each xs => exact Presentation.den xs

private def retrieved (r : Retrieval) (i : WfIri) : Option (List Triple) :=
  ((r.resolve i).bind r.load).map enumerate

private theorem same (r : Retrieval) : Include.den (retrieved r) = r.fetch := by
  funext i
  unfold Include.den retrieved Retrieval.fetch
  cases (r.resolve i).bind r.load <;> simp [den]

private def input (xs : List Triple) := xs.all fun t => (ANN.value t.o).isSome

private theorem admitted {xs : List Triple} (ok : input xs = true) : Input (.ofList xs) := by
  intro t mem
  have v : (ANN.value t.o).isSome := List.all_eq_true.mp ok t mem
  cases e : t.o <;> simp [e, ANN.value, Spec11.Term11] at v ⊢
  exact v

/-- CP 2.2 finishes before property and class names are disambiguated.
The header is extracted *after* all headerless includes. -/
structure Entry (r : Retrieval) (id : WfIri) where
  raw : FiniteGraph
  expanded : List Triple
  result : HeaderResult
  loaded : r.load id = some raw
  original : Input raw.denote
  merged : Includes r.fetch raw.denote (.ofList expanded)
  valid : Input (.ofList expanded)
  header : checkedHeader expanded = some result
  available : ∀ i ∈ result.imports, (r.resolve i).isSome = true

private def need {α : Type} (x : Option α) (err : Failure) :
    Except Failure {a : α // x = some a} :=
  match x with
  | some a => .ok ⟨a,rfl⟩
  | none => .error err

def inspect (r : Retrieval) (limits : Limits) (id : WfIri) :
    Except Failure (Entry r id) := do
  let ⟨raw,h⟩ ← need (r.load id) (.unavailable id)
  let xs := enumerate raw
  if orig : input xs then
    -- Two different parents can include the same headerless graph.
    -- Tag a copy with the parent's length-delimited document key.
    -- Apartness is checked again against all caller-supplied labels.
    let scope := s!"include_{id.val.length}_{id.val}_"
    let some ys := Include.expand (retrieved r) limits.pairsPerDocument xs scope |
      throw (.includeLimit id)
    if valid : input ys.val then
      let ⟨result,found⟩ ← need (checkedHeader ys.val) (.header id)
      match checked : result.imports.find? (fun i => (r.resolve i).isNone) with
      | some missing => throw (.unresolved missing)
      | none =>
        have complete : ∀ i ∈ result.imports, (r.resolve i).isSome = true := by
          intro i hi
          have found := List.find?_eq_none.mp checked i hi
          cases e : r.resolve i <;> simp [e] at found ⊢
        have step : Includes r.fetch raw.denote (.ofList ys.val) := by
          rw [← same, ← den]
          exact ys.property
        return ⟨raw,ys.val,result,h,by rw [← den]; exact admitted orig,
          step,admitted valid,found,complete⟩
    else throw (.input id)
  else throw (.input id)

/-- Keeping an error for each failed entry prevents an unreachable
bad document from blocking a different closure. -/
abbrev Table (r : Retrieval) := (i : WfIri) → Except Failure (Entry r i)

namespace Table
variable {r : Retrieval} (t : Table r)

def targets (i : WfIri) : List WfIri :=
  match t i with
  | .ok e => e.result.imports
  | .error _ => []

def edges (i : WfIri) := (targets t i).filterMap r.resolve

/-- The index type is total. The empty slots below are never accepted
for a reachable key. Every such key must pass `inspect` independently. -/
def index : Index WfIri where
  resolve := r.resolve
  raw i := match t i with
    | .ok e => e.raw.denote
    | .error _ => ∅
  expanded i := match t i with
    | .ok e => .ofList e.expanded
    | .error _ => ∅
  header i := match t i with
    | .ok e => e.result.header
    | .error _ => ⟨.bnode "",none,fun _ => False⟩

theorem imports_iff (o i : WfIri) : ((index t).header o).imports i ↔ i ∈ targets t o := by
  simp only [index,targets]
  cases t o <;> simp [HeaderResult.header]

theorem edge_eq : (index t).edge = fun o p => p ∈ edges t o := by
  funext o p
  apply propext
  simp only [Index.edge,imports_iff,edges,List.mem_filterMap]
  rfl

theorem requested_iff {root : WfIri} {keys : List WfIri}
    (h : ∀ i, i ∈ keys ↔ Closure (index t).edge root i) (start i : WfIri) :
    (index t).requested start root i ↔ i ∈ start :: keys.flatMap (targets t) := by
  simp only [Index.requested, List.mem_cons, List.mem_flatMap, imports_iff, h]

theorem analyzed {root start : WfIri} {keys : List WfIri}
    (first : r.resolve start = some root)
    (reach : ∀ i, i ∈ keys ↔ Closure (index t).edge root i)
    (ok : ∀ i ∈ keys, ∃ e, t i = .ok e) :
    (index t).Analyzed r.fetch start root := by
  have ready (p) (path : Closure (index t).edge root p) := ok p ((reach p).mpr path)
  refine ⟨first,⟨_,requested_iff t reach start⟩,?_,?_⟩
  · intro i asked
    have get : ∃ p, r.resolve i = some p ∧ Closure (index t).edge root p := by
      rcases asked with rfl | ⟨o,path,used⟩
      · exact ⟨_,first,.self⟩
      obtain ⟨e,he⟩ := ready o path
      have member := (imports_iff t o i).mp used
      simp only [targets,he] at member
      obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (e.available _ member)
      exact ⟨p,hp,.step path ⟨i,used,hp⟩⟩
    obtain ⟨p,hp,path⟩ := get
    obtain ⟨e,he⟩ := ready p path
    exact ⟨p,hp,by simp [Retrieval.fetch,hp,e.loaded,index,he]⟩
  · intro o path
    obtain ⟨e,he⟩ := ready o path
    simp only [index,he]
    exact ⟨e.original,e.merged,e.valid,((checkedHeader_iff ..).mp ⟨_,e.header,rfl⟩).1⟩

end Table

#print axioms inspect
#print axioms Table.analyzed
end L4Factoidal.OWL.Mapping.Resolve
