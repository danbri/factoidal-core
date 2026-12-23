/-
OWL 2 Structural Specification §11.2, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Decide the existence of a strict partial order on datatype dependencies
for the finite axiom set supplied by the caller. The definition count
and the classification of built-in datatypes are separate conditions.
-/
import L4Factoidal.OWL.DatatypeOccurrences
import L4Factoidal.OWL.MappingReach
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.DatatypeOrderCheck
open Struct Struct.Structural Struct.DL Struct.DL.Datatype L4Factoidal.RDF

private def edges : Axiom → List (WfIri × WfIri)
  | .datatypeDefinition _ d r => (TypingCheck.rangeTypes r).map (·, d)
  | _ => []

/-- Edges point from a referenced datatype to the defined datatype.
Only the defining range contributes, excluding annotations on the axiom. -/
def dependencies (o : Ontology) : List (WfIri × WfIri) := o.axioms.flatMap edges

theorem mem_dependencies (o : Ontology) (x y : WfIri) :
    (x, y) ∈ dependencies o ↔ dependency (ontologyId o.written).axioms x y := by
  rw [dependencies, List.mem_flatMap]
  constructor
  · rintro ⟨a, mem, e⟩
    unfold edges at e
    split at e
    · obtain ⟨_, hit, eq⟩ := List.mem_map.mp e
      cases eq
      exact ⟨_, _, ⟨_, mem, rfl⟩, (TypingCheck.mem_range ..).mp hit⟩
    · contradiction
  · rintro ⟨ns, r, ⟨a, mem, eq⟩, hit⟩
    cases a <;> cases eq
    exact ⟨_, mem, List.mem_map.mpr ⟨_, (TypingCheck.mem_range ..).mpr hit, rfl⟩⟩

private def outgoing (es : List (WfIri × WfIri)) (x : WfIri) : List WfIri :=
  (es.filter fun e => e.1 == x).map Prod.snd

private theorem mem_outgoing (es : List (WfIri × WfIri)) (x y : WfIri) :
    y ∈ outgoing es x ↔ (x, y) ∈ es := by
  simp only [outgoing, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨e, rfl⟩, rfl⟩
    exact e
  · exact fun e => ⟨(x, y), ⟨e, rfl⟩, rfl⟩

/-- Reuse the finite traversal with dependency edges. The start and
every edge target cover all reachable names, even on a cycle. -/
private def visit (es : List (WfIri × WfIri)) (x : WfIri) :
    {ys : List WfIri // ∀ y, y ∈ ys ↔ Imports.Closure (fun a b => b ∈ outgoing es a) x y} :=
  (Mapping.Reach.closure (outgoing es) (es.length + 1) x).get (by
    apply (Mapping.Reach.closure_iff ..).mpr
    refine ⟨x :: es.map Prod.snd, by simp, ?_⟩
    intro y reached
    cases reached with
    | self => exact List.mem_cons_self
    | @step a _ _ e =>
      exact List.mem_cons_of_mem x (List.mem_map.mpr ⟨(a, y), (mem_outgoing ..).mp e, rfl⟩))

/-- A dependency path has a last edge. The traversal's reflexive
closure alone would make every vertex appear cyclic. -/
private theorem path_iff (ax : AxiomId → Prop) (x y : WfIri) :
    Path ax x y ↔ ∃ q, Imports.Closure (dependency ax) x q ∧ dependency ax q y := by
  constructor
  · have follow {a b} (prefixPath : Imports.Closure (dependency ax) x a) (p : Path ax a b) :
        ∃ q, Imports.Closure (dependency ax) x q ∧ dependency ax q b := by
      induction p with
      | edge e => exact ⟨_, prefixPath, e⟩
      | trans _ _ left right =>
        obtain ⟨q, h, e⟩ := left prefixPath
        exact right (.step h e)
    exact follow .self
  · rintro ⟨q, h, last⟩
    induction h generalizing y with
    | self => exact .edge last
    | step _ e ih => exact .trans (ih _ e) (.edge last)

/-- Positive reachability, including the starting datatype exactly
when it occurs on a cycle. -/
def reachable (es : List (WfIri × WfIri)) (x : WfIri) : List WfIri :=
  Mapping.Reach.positive (outgoing es) (visit es x).val

theorem mem_reachable (o : Ontology) (x y : WfIri) :
    y ∈ reachable (dependencies o) x ↔ Path (ontologyId o.written).axioms x y := by
  rw [reachable, Mapping.Reach.positive_iff (visit _ _).property, path_iff]
  simp only [mem_outgoing, mem_dependencies]

/-- Every cycle passes through an edge target. With no dependency
edges no traversal is performed. -/
def check (o : Ontology) : Bool :=
  let es := dependencies o
  (es.map Prod.snd).eraseDups.all fun x => !(reachable es x).contains x

theorem check_iff (o : Ontology) :
    check o = true ↔ Ordered (ontologyId o.written).axioms := by
  rw [ordered_iff_acyclic]
  simp only [check, List.all_eq_true, List.mem_eraseDups, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, mem_reachable]
  constructor
  · intro ok x cycle
    obtain ⟨q, _, e⟩ := (path_iff ..).mp cycle
    exact ok x (List.mem_map.mpr ⟨(q, x), (mem_dependencies ..).mpr e, rfl⟩) cycle
  · exact fun ok x _ => ok x

theorem check_congr {p q : Ontology}
    (same : (ontologyId p.written).axioms = (ontologyId q.written).axioms) :
    check p = check q := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff, same]

#print axioms mem_dependencies
#print axioms mem_reachable
#print axioms check_iff
#print axioms check_congr
end L4Factoidal.OWL.DatatypeOrderCheck
