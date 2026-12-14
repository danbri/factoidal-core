/-
Checked population of OWL 2 families from RDF graphs, Structural
Specification §3.6 CP 1–5. Retrieval and RDF parsing are parameters.
The finite client checks every reachable key, its own declarations,
all imported declarations and the separation of anonymous individuals.
DL and profile conditions remain separate.
-/
import L4Factoidal.OWL.MappingResolve
import L4Factoidal.OWL.MappingApartCheck
import L4Factoidal.OWL.MappingDirectCheck

namespace L4Factoidal.OWL.Mapping.Resolve
open L4Factoidal.RDF Struct Struct.Imports Struct.Structural

variable {r : Retrieval}

namespace Table

/-- Cache exactly the successful results needed for the rest of
the traversal. Any error at a reachable key fails the whole family. -/
private def validate (t : Table r) (keys : List WfIri) :
    Except Failure {u : Table r // u = t ∧ ∀ i ∈ keys, ∃ e, u i = .ok e} :=
  match keys with
  | [] => .ok ⟨t,rfl,by simp⟩
  | k :: ks => do
    match h : t k with
    | .error err => throw err
    | .ok e =>
      let rest ← validate t ks
      let u : Table r := fun i => if eq : k = i then .ok (eq ▸ e) else rest.val i
      have same : u = t := by
        funext i
        by_cases he : k = i
        · subst i
          simp [u,h]
        · simp [u,he,rest.property.1]
      return ⟨u,same,by
        intro i hi
        rw [same]
        rcases List.mem_cons.mp hi with eq | mem
        · subst i; exact ⟨e,h⟩
        · rw [← rest.property.1]; exact rest.property.2 _ mem⟩

variable (t : Table r)

def localDecl (o : WfIri) : List (EntityKind × WfIri) :=
  match t o with
  | .ok e => declarations (declarationResidualList e.result.rest)
  | .error _ => []

private theorem local_eq (o : WfIri) (present : ∃ e, t o = .ok e) :
    ofDeclarations (localDecl t o) = Decl ((index t).body o) := by
  obtain ⟨e,he⟩ := present
  simp only [localDecl,he,Index.body,index]
  rw [declarations_eq,declarationResidualList_eq,residual_eq (checkedHeader_some.mp e.header).1]

/-- CP 3.1 reads declarations of directly and indirectly imported
ontologies. The local declarations and built-ins are added by AllDecl. -/
def scope (fuel : Nat) (o : WfIri)
    (present : ∀ i, Closure (index t).edge o i → ∃ e, t i = .ok e) :
    Except Failure {imp : List (EntityKind × WfIri) //
      ofDeclarations imp = (index t).imported o} := do
  let some visited := Reach.closure (edges t) fuel o | throw (.documentLimit o)
  let sources := Reach.positive (edges t) visited.val
  have paths (i) : i ∈ sources ↔ (index t).imports o i := by
    rw [Index.imports,edge_eq]
    exact Reach.positive_iff visited.property i
  return ⟨(sources.flatMap (localDecl t)).eraseDups,by
    funext k i
    apply propext
    rw [ofDeclarations,List.mem_eraseDups,List.mem_flatMap,Index.imported]
    refine exists_congr fun j => ?_
    rw [paths]
    exact and_congr_right fun h => by
      change ofDeclarations (localDecl t j) k i ↔ _
      rw [local_eq t j (present j h.path)]⟩

end Table

/-- A complete family witness. No proof fields are needed at runtime. -/
structure Result (r : Retrieval) (start : WfIri) where
  root : WfIri
  keys : List WfIri
  docs : WfIri → Ontology
  index : Index WfIri
  resolution : index.resolve = r.resolve
  reachable : ∀ i, i ∈ keys ↔ Closure index.edge root i
  mapping : index.Populated r.fetch start root (fun o => (docs o).denote axiomId annotationId)
  separated : Apart DL.uses (fun i => (docs i).written.axioms)

variable {start : WfIri}

namespace Result

def family (out : Result r start) : DL.Family WfIri :=
  ⟨fun o => (out.docs o).written,out.index.resolve,out.separated⟩

theorem linked (out : Result r start) :
    out.index.Linked r.fetch start out.root
      (fun o => (out.docs o).denote axiomId annotationId) out.family :=
  DirectCheck.linked out.mapping out.separated

end Result

private def gather (t : Table r) (fuel : Nat) (root : WfIri)
    (valid : ∀ i, Closure (Table.index t).edge root i → ∃ e, t i = .ok e)
    (keys : List WfIri) (subset : ∀ i ∈ keys, Closure (Table.index t).edge root i) :
    Except Failure {docs : WfIri → Ontology //
      (∀ i ∈ keys, ∃ g imp, FiniteGraph.denote g = (Table.index t).expanded i ∧
        ofDeclarations imp = (Table.index t).imported i ∧ Checked.populate g imp = some (docs i)) ∧
      ∀ i, i ∉ keys → (docs i).axioms = []} :=
  match keys with
  | [] => .ok ⟨fun _ => {},by simp⟩
  | i :: rest => do
    match h : t i with
    | .error err => throw err
    | .ok e =>
      have incl (j) (path : Closure (Table.index t).edge i j) :
          Closure (Table.index t).edge root j := by
        induction path with
        | self => exact subset i (List.mem_cons_self ..)
        | step _ edge ih => exact .step ih edge
      let imp ← Table.scope t fuel i (fun j path => valid j (incl j path))
      let g := FiniteGraph.ofList e.expanded
      match ok : Checked.populate g imp.val with
      | none => throw (.population i)
      | some o =>
        let tail ← gather t fuel root valid rest (fun j mem => subset j (List.mem_cons_of_mem _ mem))
        return ⟨fun j => if j = i then o else tail.val j,by
          constructor
          · intro j mem
            by_cases ne : j = i
            · subst j
              simp only [↓reduceIte]
              exact ⟨g,_,by simp [g,Table.index,h],imp.property,ok⟩
            · simp only [ne,↓reduceIte]
              exact tail.property.1 _ ((List.mem_cons.mp mem).resolve_left ne)
          · intro j absent
            simp only [List.mem_cons,not_or] at absent
            obtain ⟨ne,no⟩ := absent
            simp only [ne,↓reduceIte]
            exact tail.property.2 _ no⟩

/-- Every error is a refusal by this finite client. In particular a
resource limit or a scope collision is not a negative DL judgement. -/
def read (r : Retrieval) (limits : Limits) (start : WfIri) : Except Failure (Result r start) :=
  match first : r.resolve start with
  | none => .error (.unresolved start)
  | some root => do
    let t : Table r := inspect r limits
    let some keys := Reach.closure (Table.edges t) limits.documents root |
      throw (.documentLimit root)
    let table ← Table.validate t keys.val
    have reach : ∀ i, i ∈ keys.val ↔ Closure (Table.index table.val).edge root i := by
      rw [Table.edge_eq,table.property.1]
      exact keys.property
    let docs ← gather table.val limits.documents root
      (fun i h => table.property.2 i ((reach i).mpr h)) keys.val (fun i => (reach i).mp)
    if ok : apart keys.val docs.val then
      return ⟨root,keys.val,docs.val,Table.index table.val,rfl,reach,
        Checked.populated (Table.analyzed table.val first reach table.property.2)
          (fun i path => docs.property.1 i ((reach i).mpr path)),
        apart_sound docs.property.2 ok⟩
    else throw .sharedAnonymous

#print axioms Table.scope
#print axioms Result.linked
#print axioms read

end L4Factoidal.OWL.Mapping.Resolve
