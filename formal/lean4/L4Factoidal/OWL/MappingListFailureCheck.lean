/-
Finite decision procedure for existence of a Table 3 list pattern.
Search proceeds backwards from rdf:nil. One set of possible heads
serves all requests. The certificate concerns existence alone, so
the algorithm never enumerates paths, or assumes unique outgoing
edges at a cell.
-/
import L4Factoidal.OWL.MappingListFailure
import L4Factoidal.OWL.MappingListRoots

namespace L4Factoidal.OWL.Mapping.ListFailure
open L4Factoidal.RDF

private def hasFirst (xs : List Triple) (x : BNodeId) : Bool :=
  xs.any fun t => decide (t.s = .bnode x ∧ t.p = rdfFirst)

private theorem hasFirst_iff {xs : List Triple} {x : BNodeId} :
    hasFirst xs x = true ↔ ∃ y, (⟨.bnode x, rdfFirst, y⟩ : Triple) ∈ GraphDen.ofList xs := by
  simp only [hasFirst, List.any_eq_true, decide_eq_true_eq, GraphDen.mem_ofList]
  exact ⟨fun ⟨⟨_,_,y⟩, h, rfl, rfl⟩ => ⟨y,h⟩, fun ⟨y,h⟩ => ⟨_,h,rfl,rfl⟩⟩

/-- Each round produces at most one candidate per rest edge, plus
rdf:nil. Multiple occurrences have no effect on the membership test. -/
private def extend (xs : List Triple) (known : List Term) : List Term :=
  .iri rdfNil :: xs.filterMap fun t =>
    match t.s with
    | .iri _ => none
    | .bnode x =>
      if t.p = rdfRest ∧ t.o ∈ known ∧ hasFirst xs x then some (.bnode x) else none

private theorem extend_iff {xs : List Triple} {known : List Term} {h : Term} :
    h ∈ extend xs known ↔ h = .iri rdfNil ∨
      ∃ x y z, (⟨.bnode x, rdfFirst, y⟩ : Triple) ∈ GraphDen.ofList xs ∧
        (⟨.bnode x, rdfRest, z⟩ : Triple) ∈ GraphDen.ofList xs ∧ z ∈ known ∧ h = .bnode x := by
  rw [extend, List.mem_cons, List.mem_filterMap]
  apply or_congr_right
  constructor
  · rintro ⟨⟨s,p,z⟩, e, someHead⟩
    cases s with
    | iri => contradiction
    | bnode x =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, hasFirst_iff] at someHead
      obtain ⟨⟨rfl,hz,y,f⟩,rfl⟩ := someHead
      exact ⟨x,y,z,f,e,hz,rfl⟩
  · rintro ⟨x,y,z,f,e,hz,rfl⟩
    refine ⟨⟨.bnode x,rdfRest,z⟩,e,?_⟩
    simp [hz,hasFirst_iff.mpr (show ∃ v, (⟨.bnode x,rdfFirst,v⟩ : Triple) ∈
      GraphDen.ofList xs from ⟨y,f⟩)]

private def scan (xs : List Triple) : Nat → List Term → List Term
  | 0, known => known
  | n+1, known =>
    let next := extend xs known
    if next.all (known.contains ·) then known else scan xs n next

private theorem scan_sound {xs : List Triple} (n : Nat) (known : List Term)
    (valid : ∀ h ∈ known, ∃ a, ListPattern (GraphDen.ofList xs) h a) :
    ∀ h ∈ scan xs n known, ∃ a, ListPattern (GraphDen.ofList xs) h a := by
  induction n generalizing known with
  | zero => exact valid
  | succ n ih =>
    rw [scan]
    split
    · exact valid
    · apply ih
      intro h hh
      rcases extend_iff.mp hh with rfl | ⟨x, y, z, f, r, hz, rfl⟩
      · exact ⟨_, .nil⟩
      · exact prepend f r (valid z hz)

/-- A round adds all the heads of patterns of length k+1, given
coverage through k. Stabilization yields coverage of every length. -/
private theorem scan_complete {xs : List Triple} (n k : Nat) (known : List Term)
    (covers : ∀ {h a}, ListPattern (GraphDen.ofList xs) h a → a.cells.length ≤ k → h ∈ known)
    {h a} (p : ListPattern (GraphDen.ofList xs) h a) (bound : a.cells.length ≤ k + n) :
    h ∈ scan xs n known := by
  induction n generalizing k known with
  | zero => exact covers p bound
  | succ n ih =>
    rw [scan]
    split
    · rename_i stable
      have back : ∀ t ∈ extend xs known, t ∈ known := by simpa using stable
      have closed : Closed (GraphDen.ofList xs) (· ∈ known) :=
        ⟨back _ (extend_iff.mpr (.inl rfl)),
          fun x y z f r hz => back _ (extend_iff.mpr (.inr ⟨x,y,z,f,r,hz,rfl⟩))⟩
      exact closed.contains p
    · apply ih (k+1) _ _ (by omega)
      intro t c q len
      cases q with
      | nil => exact extend_iff.mpr (.inl rfl)
      | cons f r more _ =>
        exact extend_iff.mpr (.inr ⟨_,_,_,f,r,covers more (Nat.le_of_succ_le_succ len),rfl⟩)

private def reachable (xs : List Triple) := scan xs xs.length [.iri rdfNil]

private theorem mem_reachable {xs : List Triple} {h : Term} :
    h ∈ reachable xs ↔ ∃ a, ListPattern (GraphDen.ofList xs) h a := by
  constructor
  · apply scan_sound
    intro v hv
    cases List.mem_singleton.mp hv
    exact ⟨_, .nil⟩
  · rintro ⟨a,p⟩
    refine scan_complete _ 0 _ ?_ p (by simpa using ListCheck.cells_bound p)
    intro t c q len
    cases q with
    | nil => simp
    | cons => exact (Nat.not_succ_le_zero _ len).elim

/-- True exactly when this particular head cannot match Table 3,
even in a subgraph. False leaves uniqueness, separation, arity and
all requirements of the enclosing OWL construct open. -/
def check (xs : List Triple) (head : Term) : Bool := !(reachable xs).contains head

theorem check_iff {xs : List Triple} {head : Term} :
    check xs head = true ↔ NoSequence (GraphDen.ofList xs) head := by
  simp [check, noSequence_iff, mem_reachable]

theorem sound {xs : List Triple} {head : Term} (h : check xs head = true)
    {g : GraphDen} (sub : g ⊆ GraphDen.ofList xs) (ys : List Term) : ¬ Sequence head ys g :=
  check_iff.mp h sub ys

theorem check_congr {xs ys : List Triple} (same : GraphDen.ofList xs = .ofList ys) (head : Term) :
    check xs head = check ys head := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff, same]

/-- Scan once for all list predicate objects. A true result is local
evidence about one of these objects. The surrounding rules determine
whether that occurrence actually requires a sequence. -/
def checkAny (xs : List Triple) : Bool :=
  let possible := reachable xs
  (ListCheck.heads xs).any fun h => !possible.contains h

theorem checkAny_iff {xs : List Triple} :
    checkAny xs = true ↔ ∃ h, ListHead (GraphDen.ofList xs) h ∧ NoSequence (GraphDen.ofList xs) h := by
  simp [checkAny, ListCheck.mem_heads, mem_reachable, noSequence_iff]

/-- This is one reason for the stronger whole-graph list check to fail.
For instance, a graph with two valid alternatives can fail that check
without any impossible head. -/
theorem checkGraph_false {xs : List Triple} (bad : checkAny xs = true) :
    ListCheck.checkGraph xs = false := by
  obtain ⟨_, required, absent⟩ := checkAny_iff.mp bad
  exact Bool.eq_false_iff.mpr fun ok => absent.not_family required (ListCheck.checkGraph_sound ok).family

theorem checkAny_congr {xs ys : List Triple} (same : GraphDen.ofList xs = .ofList ys) :
    checkAny xs = checkAny ys := by
  apply Bool.eq_iff_iff.mpr
  rw [checkAny_iff, checkAny_iff, same]

#print axioms check_iff
#print axioms sound
#print axioms check_congr
#print axioms checkAny_iff
#print axioms checkGraph_false
#print axioms checkAny_congr

end L4Factoidal.OWL.Mapping.ListFailure
