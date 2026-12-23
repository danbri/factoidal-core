/-
Finite checker for OWL 2 Mapping §3 Table 3. The input is an enumeration
of a graph in one blank-node scope and an enumeration of the requested
main nodes. The proofs relate both enumerations to sets.
-/
import L4Factoidal.OWL.MappingList

namespace L4Factoidal.OWL.Mapping.ListCheck
open L4Factoidal.RDF

private def objects (g : List Triple) (x : BNodeId) (p : WfIri) : List Term :=
  (g.filter fun t => decide (t.s = .bnode x ∧ t.p = p)).map (·.o)

private theorem mem_objects {g : List Triple} {x : BNodeId} {p : WfIri} {v : Term} :
    v ∈ objects g x p ↔ (⟨.bnode x, p, v⟩ : Triple) ∈ GraphDen.ofList g := by
  simp only [objects, List.mem_map, List.mem_filter, decide_eq_true_eq, GraphDen.mem_ofList]
  constructor
  · rintro ⟨⟨s, q, y⟩, ⟨h, rfl, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨⟨.bnode x, p, v⟩, ⟨h, rfl, rfl⟩, rfl⟩

private def only : List Term → Option Term
  | [] => none
  | y :: ys => if ys.all (fun z => decide (z = y)) then some y else none

private theorem only_iff {ts : List Term} {v : Term} :
    only ts = some v ↔ v ∈ ts ∧ ∀ u ∈ ts, ∀ w ∈ ts, u = w := by
  cases ts with
  | nil => simp [only]
  | cons y ys =>
    rw [only, Option.ite_none_right_eq_some, Option.some.injEq]
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨same, rfl⟩
      have all : ∀ x ∈ y :: ys, x = y := by
        intro x hx
        exact (List.mem_cons.mp hx).elim id (same x)
      exact ⟨List.mem_cons_self .., fun u hu w hw => (all u hu).trans (all w hw).symm⟩
    · rintro ⟨hv, same⟩
      exact ⟨fun z hz => same z (List.mem_cons_of_mem _ hz) y (List.mem_cons_self ..),
        same y (List.mem_cons_self ..) v hv⟩

/-- Read a unique object, allowing repeated occurrences of the same triple. -/
def slot (g : List Triple) (x : BNodeId) (p : WfIri) := only (objects g x p)

/-- Refinement.
Says: lookup succeeds exactly for a present, locally functional edge.
Does not say: the predicate is functional at other nodes. -/
theorem slot_iff {g : List Triple} {x : BNodeId} {p : WfIri} {v : Term} :
    slot g x p = some v ↔
      (⟨.bnode x, p, v⟩ : Triple) ∈ GraphDen.ofList g ∧ FunctionalAt (GraphDen.ofList g) x p := by
  simp only [slot, only_iff, mem_objects, FunctionalAt]
  exact and_congr_right fun _ =>
    ⟨fun eq u w hu hw => eq u hu w hw, fun eq u hu w hw => eq u w hu hw⟩

private def walk (g : List Triple) : Nat → Term → Option Collection
  | 0, _ => none
  | _ + 1, .iri i => if i = rdfNil then some .empty else none
  | n + 1, .bnode x => do
      let y ← slot g x rdfFirst
      let next ← slot g x rdfRest
      let tail ← walk g n next
      if x ∈ tail.cells then none else some (.cons x y tail)
  | _ + 1, _ => none

private theorem walk_iff (g : List Triple) (n : Nat) (h : Term) (a : Collection) :
    walk g n h = some a ↔ ExactList (GraphDen.ofList g) h a ∧ a.cells.length < n := by
  induction n generalizing h a with
  | zero => simp [walk]
  | succ n ih =>
    cases h with
    | iri i =>
      rw [walk, Option.ite_none_right_eq_some, Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨.nil, by simp [Collection.Closed, Collection.empty]⟩, Nat.zero_lt_succ _⟩
      · rintro ⟨⟨p, _⟩, _⟩; cases p; exact ⟨rfl, rfl⟩
    | bnode x =>
      simp only [walk, bind, Option.bind_eq_some_iff, slot_iff, ih,
        Option.ite_none_left_eq_some, Option.some.injEq]
      constructor
      · rintro ⟨y, ⟨fy, ff⟩, next, ⟨rn, rr⟩, tail, ⟨⟨more, closed⟩, len⟩, fresh, rfl⟩
        refine ⟨⟨.cons fy rn more fresh, ?_⟩, Nat.succ_lt_succ len⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | ht
        · exact ⟨ff, rr⟩
        · exact closed z ht
      · rintro ⟨⟨p, closed⟩, len⟩
        cases p with
        | cons fy rn more fresh =>
          have hh := closed _ (List.mem_cons_self ..)
          exact ⟨_, ⟨fy, hh.1⟩, _, ⟨rn, hh.2⟩, _,
            ⟨⟨more, fun z hz => closed z (List.mem_cons_of_mem _ hz)⟩,
              Nat.lt_of_succ_lt_succ len⟩, fresh, rfl⟩
    | literal | tripleTerm =>
      constructor
      · intro he; contradiction
      · rintro ⟨⟨p, _⟩, _⟩; cases p

/-- Distinct list variables must occur as subjects. Thus even the
number of triples in a redundant enumeration bounds the list length. -/
theorem cells_bound {g : List Triple} {h : Term} {a : Collection}
    (p : ListPattern (GraphDen.ofList g) h a) : a.cells.length ≤ g.length := by
  let subjects := g.filterMap fun t => match t.s with
    | .bnode x => some x
    | _ => none
  have sub : a.cells ⊆ subjects := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact List.mem_filterMap.mpr ⟨_, p.at_position hi, rfl⟩
  exact Nat.le_trans (p.distinct.length_le_of_subset sub) (List.length_filterMap_le ..)

/-- Read one sequence. Sharing with another main node requires the
family check below. Fuel accounts for one terminal rdf:nil too. -/
def read (g : List Triple) (h : Term) : Option Collection := walk g (g.length + 1) h

theorem read_iff {g : List Triple} {h : Term} {a : Collection} :
    read g h = some a ↔ ExactList (GraphDen.ofList g) h a := by
  rw [read, walk_iff]
  exact ⟨And.left, fun p => ⟨p, Nat.lt_succ_of_le (cells_bound p.1)⟩⟩

theorem read_congr {g g' : List Triple} (same : ∀ t, t ∈ g ↔ t ∈ g') (h : Term) :
    read g h = read g' h := by
  apply Option.ext
  intro a
  rw [read_iff, read_iff, GraphDen.ofList_eq_iff.mpr same]

private def apart (a b : Collection) : Bool :=
  a.cells.all fun x => decide (x ∉ b.cells ∧ Term.bnode x ∉ b.members)

private theorem apart_iff {a b : Collection} : apart a b = true ↔ a.Apart b := by
  simp [apart, Collection.Apart]

private def compatible (left right : Term × Option Collection) : Bool :=
  match left.2, right.2 with
  | some a, some b => decide (left.1 = right.1) || apart a b
  | _, _ => false

private theorem compatible_iff {h k : Term} {u v : Option Collection} :
    compatible (h, u) (k, v) = true ↔
      ∃ a b, u = some a ∧ v = some b ∧ (h = k ∨ a.Apart b) := by
  cases u <;> cases v <;> simp [compatible, apart_iff]

/-- Compare all ordered pairs, including each root with itself, so
every requested sequence must exist. Only the supplied roots are in
scope. For a whole mapping pass supply all its list main nodes. -/
def check (g : List Triple) (heads : List Term) : Bool :=
  let rows := heads.map fun h => (h, read g h)
  rows.all fun a => rows.all (compatible a)

private theorem pairs_iff {g : List Triple} {heads : List Term} :
    check g heads = true ↔ ∀ h ∈ heads, ∀ k ∈ heads, ∃ a b,
      ExactList (GraphDen.ofList g) h a ∧ ExactList (GraphDen.ofList g) k b ∧
      (h = k ∨ a.Apart b) := by
  simp only [check, List.all_map, Function.comp_def, List.all_eq_true, compatible_iff, read_iff]

/-- Sound and complete for the Table 3 family condition together with
closure of the first and rest slots at the requested lists. -/
theorem check_iff {g : List Triple} {heads : List Term} :
    check g heads = true ↔
      ListFamily (GraphDen.ofList g) (· ∈ heads) ∧ ClosedSlots (GraphDen.ofList g) (· ∈ heads) := by
  rw [pairs_iff]
  constructor
  · intro pairs
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h hh
      obtain ⟨a, _, pa, _⟩ := pairs h hh h hh
      exact ⟨a, pa.1⟩
    · intro h k a b hh hk pa pb
      obtain ⟨x, y, px, py, disj⟩ := pairs h hh k hk
      rcases disj with rfl | apart
      · exact .inl ⟨rfl, (px.unique pa).symm.trans (px.unique pb)⟩
      · exact .inr (px.unique pa ▸ py.unique pb ▸ apart)
    · intro h a hh pa
      obtain ⟨x, _, px, _⟩ := pairs h hh h hh
      exact px.unique pa ▸ px.2
  · rintro ⟨family, slots⟩ h hh k hk
    obtain ⟨a, pa⟩ := family.total h hh
    obtain ⟨b, pb⟩ := family.total k hk
    exact ⟨a, b, ⟨pa, slots _ _ hh pa⟩, ⟨pb, slots _ _ hk pb⟩,
      (family.separate _ _ _ _ hh hk pa pb).imp_left And.left⟩

theorem sound {g : List Triple} {heads : List Term} (ok : check g heads = true) :
    ListFamily (GraphDen.ofList g) (· ∈ heads) := (check_iff.mp ok).1

theorem check_congr {g g' : List Triple} {hs hs' : List Term}
    (same : ∀ t, t ∈ g ↔ t ∈ g') (roots : ∀ h, h ∈ hs ↔ h ∈ hs') :
    check g hs = check g' hs' := by
  have eq : (fun h => h ∈ hs) = (fun h => h ∈ hs') := funext fun h => propext (roots h)
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff, GraphDen.ofList_eq_iff.mpr same, eq]

theorem check_perm {g g' : List Triple} {hs hs' : List Term}
    (triples : g.Perm g') (roots : hs.Perm hs') : check g hs = check g' hs' :=
  check_congr (fun _ => triples.mem_iff) (fun _ => roots.mem_iff)

theorem check_duplicate (g : List Triple) (hs : List Term) (t : Triple) (h : Term) :
    check (t :: t :: g) (h :: h :: hs) = check (t :: g) (h :: hs) := by
  apply check_congr <;> intro _ <;> simp

#print axioms slot_iff
#print axioms cells_bound
#print axioms read_iff
#print axioms read_congr
#print axioms check_iff
#print axioms sound
#print axioms check_congr
#print axioms check_perm
#print axioms check_duplicate
end L4Factoidal.OWL.Mapping.ListCheck
