/-
Collect the roots of OWL 2 Mapping Tables 12–16 and 18. This finite
client checks just the list conditions of a complete mapping input.
Call ListCheck.check instead for a selected family of list patterns in
a larger RDF graph that may also contain unrelated rdf:first/rest data.
-/
import L4Factoidal.OWL.MappingListCheck

namespace L4Factoidal.OWL.Mapping.ListCheck
open L4Factoidal.RDF

private instance (p : WfIri) : Decidable (ListPredicate p) := by
  unfold ListPredicate
  infer_instance

private def occurrences (g : List Triple) : List Triple :=
  g.filter fun t => decide (ListPredicate t.p)

private theorem mem_occurrences {t : Triple} {g : List Triple} :
    t ∈ occurrences g ↔ t ∈ GraphDen.ofList g ∧ ListPredicate t.p := by
  simp [occurrences]

/-- A finite presentation of the set of main nodes. The separate
uniqueness check compares the referring triples, including the subjects
and predicates, before identifying their object terms. -/
def heads (g : List Triple) : List Term := (occurrences g).map (·.o)

theorem mem_heads {h : Term} {g : List Triple} :
    h ∈ heads g ↔ ListHead (GraphDen.ofList g) h := by
  simp only [heads, List.mem_map, mem_occurrences, ListHead, and_assoc]

private def uniqueUses (g : List Triple) : Bool :=
  let uses := occurrences g
  uses.all fun t => uses.all fun u => decide (t.o = u.o → t.o ≠ .iri rdfNil → t = u)

private theorem uniqueUses_iff {g : List Triple} :
    uniqueUses g = true ↔ UniqueHeadUse (GraphDen.ofList g) := by
  simp only [uniqueUses, List.all_eq_true, mem_occurrences, decide_eq_true_eq,
    UniqueHeadUse, and_imp]

private def visited (g : List Triple) : List Collection :=
  (heads g).filterMap (read g)

private theorem mem_visited {g : List Triple} {a : Collection}
    (closed : ClosedSlots (GraphDen.ofList g) (ListHead (GraphDen.ofList g))) :
    a ∈ visited g ↔ ∃ h, ListHead (GraphDen.ofList g) h ∧ ListPattern (GraphDen.ofList g) h a := by
  simp only [visited, List.mem_filterMap, mem_heads, read_iff]
  constructor
  · rintro ⟨h, head, pat, _⟩
    exact ⟨h, head, pat⟩
  · rintro ⟨h, head, pat⟩
    exact ⟨h, head, pat, closed h a head pat⟩

private def covered (g : List Triple) : Bool :=
  let rows := visited g
  g.all fun t =>
    if t.p = rdfFirst ∨ t.p = rdfRest then
      rows.any fun a => a.cells.any fun x => decide (t.s = .bnode x)
    else true

private theorem covered_iff {g : List Triple}
    (closed : ClosedSlots (GraphDen.ofList g) (ListHead (GraphDen.ofList g))) :
    covered g = true ↔ CoversSlots (GraphDen.ofList g) := by
  simp only [covered, List.all_eq_true, ite_eq_right_iff, List.any_eq_true,
    mem_visited closed, decide_eq_true_eq, CoversSlots, GraphDen.mem_ofList]
  constructor
  · intro ok t ht slot
    obtain ⟨a, ⟨h, head, pat⟩, x, hx, hs⟩ := ok t ht slot
    exact ⟨h, head, a, pat, x, hx, hs⟩
  · intro ok t ht slot
    obtain ⟨h, head, a, pat, x, hx, hs⟩ := ok t ht slot
    exact ⟨a, ⟨h, head, pat⟩, x, hx, hs⟩

/-- Reject shared nonempty roots, invalid patterns, and list edges that
no pattern consumes. This does not check the containing OWL constructs. -/
def checkGraph (g : List Triple) : Bool :=
  uniqueUses g && check g (heads g) && covered g

theorem checkGraph_iff {g : List Triple} :
    checkGraph g = true ↔ GraphLists (GraphDen.ofList g) := by
  have hheads : (fun h => h ∈ heads g) = ListHead (GraphDen.ofList g) :=
    funext fun _ => propext mem_heads
  simp only [checkGraph, Bool.and_eq_true, uniqueUses_iff, check_iff, hheads]
  constructor
  · rintro ⟨⟨unique, family, closed⟩, all⟩
    exact ⟨family, closed, unique, (covered_iff closed).mp all⟩
  · intro ok
    exact ⟨⟨ok.unique, ok.family, ok.closed⟩, (covered_iff ok.closed).mpr ok.covers⟩

theorem checkGraph_sound {g : List Triple} (h : checkGraph g = true) :
    GraphLists (GraphDen.ofList g) := checkGraph_iff.mp h

theorem checkGraph_congr {g g' : List Triple} (same : ∀ t, t ∈ g ↔ t ∈ g') :
    checkGraph g = checkGraph g' := by
  apply Bool.eq_iff_iff.mpr
  rw [checkGraph_iff, checkGraph_iff, GraphDen.ofList_eq_iff.mpr same]

theorem checkGraph_perm {g g' : List Triple} (perm : g.Perm g') :
    checkGraph g = checkGraph g' :=
  checkGraph_congr (fun _ => perm.mem_iff)

theorem checkGraph_duplicate (t : Triple) (g : List Triple) :
    checkGraph (t :: t :: g) = checkGraph (t :: g) :=
  checkGraph_congr (by intro; simp)

#print axioms mem_heads
#print axioms checkGraph_iff
#print axioms checkGraph_sound
#print axioms checkGraph_congr
#print axioms checkGraph_perm
#print axioms checkGraph_duplicate
end L4Factoidal.OWL.Mapping.ListCheck
