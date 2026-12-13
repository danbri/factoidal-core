/-
SHACL property paths, Recommendation §2.3.1.
https://www.w3.org/TR/2017/REC-shacl-20170720/#property-paths

Exact membership of the scan and the indexed evaluator in the independent
relation of PathSpec. The data graph can be in any order and may have
repeated triples. The path has already been decoded.
-/
import L4Factoidal.SHACL.PathSpec
import L4Factoidal.SHACL.ShaclTheorems

namespace L4Factoidal.SHACL
open L4Factoidal.RDF Spec

/-! ## Converse -/

private theorem same_iff (a b : Term) : a.sameTerm b = true ↔ a = b := by
  have same : a.sameTerm b = a.eqb b := by
    induction a generalizing b with
    | tripleTerm _ _ _ ih => cases b <;> simp [Term.sameTerm, Term.eqb, ih]
    | _ => cases b <;> rfl
  rw [same, Term.eqb_iff_eq]

private theorem mem_subjectsOf_iff (g : Graph) (x : Term) (i : WfIri) (y : Term) :
    x ∈ subjectsOf g i y ↔ Edge (.ofList g) x i y := by
  simp only [subjectsOf, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    same_iff]
  constructor
  · rintro ⟨⟨s, p, o⟩, ⟨ht, hp, ho⟩, rfl⟩
    exact ⟨s, rfl, by rw [← hp, ← ho]; exact ht⟩
  · rintro ⟨s, rfl, ht⟩
    exact ⟨⟨s, i, y⟩, ⟨ht, rfl, rfl⟩, rfl⟩

theorem Path.invert_iff (g : GraphDen) (p : Path) (x y : Term) :
    Reaches g p.invert x y ↔ Reaches g p y x := by
  induction p using Path.rec
      (motive_2 := fun ps =>
        (∀ x y, Sequence g (Path.invertList ps).reverse x y ↔ Sequence g ps y x) ∧
        (∀ x y, Spec.Alternative g (Path.invertList ps) x y ↔ Spec.Alternative g ps y x))
      generalizing x y with
  | pred pr => simp only [Path.invert, Reaches]
  | inverse p _ => simp only [Path.invert, Reaches]
  | seq ps ih => simp only [Path.invert, Reaches, ih.1]
  | alt ps ih => simp only [Path.invert, Reaches, ih.2]
  | zeroOrMore p ih =>
    simp only [Path.invert, Reaches, plus_flip ih, eq_comm (a := x)]
  | oneOrMore p ih => simp only [Path.invert, Reaches, plus_flip ih]
  | zeroOrOne p ih => simp only [Path.invert, Reaches, ih, eq_comm (a := x)]
  | nil => simp [Path.invertList, Sequence, Spec.Alternative, eq_comm]
  | cons p ps ih rest =>
    constructor
    · intro a b
      simp only [Path.invertList, List.reverse_cons, sequence_append, Sequence, ih, rest.1]
      simp [and_comm]
    · intro a b
      simp only [Path.invertList, Spec.Alternative, ih, rest.2]

private theorem listFuel_reverse (n : Nat) (ps : List Path) :
    Path.listFuel n ps.reverse = Path.listFuel n ps := by
  have append (as bs : List Path) :
      Path.listFuel n (as ++ bs) + 1 = Path.listFuel n as + Path.listFuel n bs := by
    induction as with
    | nil => simp [Path.listFuel, Nat.add_comm]
    | cons a as ih => simp only [List.cons_append, Path.listFuel]; omega
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons]
    have h := append ps.reverse [p]
    simp only [Path.listFuel, ih] at h ⊢
    omega

private theorem fuel_invert (n : Nat) (p : Path) : p.invert.fuel n ≤ p.fuel n := by
  induction p using Path.rec
      (motive_2 := fun ps => Path.listFuel n (Path.invertList ps) ≤ Path.listFuel n ps) with
  | inverse p _ => cases p <;> simp [Path.invert, Path.fuel]
  | _ => simp only [Path.invertList, Path.invert, Path.fuel, Path.listFuel, listFuel_reverse] <;> omega

/-! ## Bounds on the set of reachable nodes -/

private def Preserves (D : Term → Prop) (R : Term → Term → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → (D x ↔ D y)

private theorem Preserves.plus {D R} (h : Preserves D R) : Preserves D (Plus R) := by
  intro x y walk
  induction walk with
  | first e => exact h e
  | step _ e ih => exact ih.trans (h e)

private theorem preserves_path (g : GraphDen) (D : Term → Prop)
    (edge : ∀ x i y, Edge g x i y → (D x ↔ D y)) (p : Path) : Preserves D (Reaches g p) := by
  induction p using Path.rec
      (motive_2 := fun ps => Preserves D (Sequence g ps) ∧ Preserves D (Spec.Alternative g ps)) with
  | pred i => rw [Reaches]; exact fun {x y} => edge x i y
  | inverse p ih => rw [Reaches]; exact fun _ _ h => (ih h).symm
  | seq ps ih => rw [Reaches]; exact ih.1
  | alt ps ih => rw [Reaches]; exact ih.2
  | oneOrMore p ih => rw [Reaches]; exact ih.plus
  | zeroOrMore p ih =>
    rw [Reaches]
    rintro x y (rfl | h)
    · rfl
    · exact ih.plus h
  | zeroOrOne p ih =>
    rw [Reaches]
    rintro x y (rfl | h)
    · rfl
    · exact ih h
  | nil => simp [Preserves, Sequence, Spec.Alternative]
  | cons p ps ih rest =>
    rw [Sequence, Spec.Alternative]
    constructor
    · rintro x y ⟨z, ha, hb⟩
      exact (ih ha).trans (rest.1 hb)
    · rintro x y (ha | hb)
      · exact ih ha
      · exact rest.2 hb

/-- An arbitrary number of path steps stays in the set of subjects,
objects and the focus node. Thus a strictly growing frontier is bounded. -/
private theorem frontier_bound {g : Graph} {x : Term} {p : Path} {frontier : List Term}
    (nd : frontier.Nodup)
    (all : ∀ y ∈ frontier, Plus (Reaches (.ofList g) p) x y) :
    frontier.length ≤ 2 * g.length + 1 := by
  let nodes := x :: (g.map (fun t => t.s.toTerm) ++ g.map Triple.o)
  have edge : ∀ a i b, Edge (.ofList g) a i b → (a ∈ nodes ↔ b ∈ nodes) := by
    rintro a i b ⟨s, rfl, ht⟩
    have hs : s.toTerm ∈ g.map (fun t => t.s.toTerm) :=
      List.mem_map.mpr ⟨⟨s, i, b⟩, ht, rfl⟩
    have ho : b ∈ g.map Triple.o := List.mem_map.mpr ⟨⟨s, i, b⟩, ht, rfl⟩
    simp [nodes, hs, ho]
  have sub : frontier ⊆ nodes := by
    intro y hy
    exact ((preserves_path _ _ edge p).plus (all y hy)).mp (List.mem_cons_self ..)
  simpa [nodes, Nat.two_mul] using nd.length_le_of_subset sub

/-! ## Correctness at a sufficient budget

The induction is on the remaining fuel. To take another closure step the
current frontier must grow strictly. The budget left for evaluating the
inner path therefore remains sufficient even at the final iteration. -/

private def Accurate (g : Graph) (fuel : Nat) : Prop :=
  ∀ p : Path, p.fuel g.length ≤ fuel → ∀ x y,
    y ∈ evalPathFuel g x p fuel ↔ Reaches (GraphDen.ofList g) p x y

private theorem plus_iff {g : Graph} {fuel : Nat} {p : Path} {x : Term}
    (ih : ∀ n < fuel, Accurate g n) {frontier : List Term} (nd : frontier.Nodup)
    (first : ∀ y, Reaches (.ofList g) p x y → y ∈ frontier)
    (walk : ∀ y ∈ frontier, Plus (Reaches (.ofList g) p) x y)
    (budget : p.fuel g.length + 2 * g.length + 2 ≤ fuel + frontier.length)
    (z : Term) : z ∈ evalPlusFuel g frontier p fuel ↔ Plus (Reaches (.ofList g) p) x z := by
  induction fuel generalizing frontier with
  | zero =>
    have := frontier_bound nd walk
    omega
  | succ fuel rec =>
    have size := frontier_bound nd walk
    have valid := ih fuel (Nat.lt_succ_self _) p (by omega)
    rw [evalPlusFuel]
    split
    · rename_i stopped
      clear rec
      refine ⟨walk z, ?_⟩
      intro path
      induction path with
      | first edge => exact first _ edge
      | step _ edge prev =>
        have reached := evalPlusFuel_step nd prev ((valid _ _).mpr edge)
        rw [evalPlusFuel, if_pos stopped] at reached
        exact reached
    · rename_i grows
      refine rec (fun n hn => ih n (by omega)) (dedupTerms_nodup _) ?_ ?_ (by omega)
      · intro y h
        rw [mem_dedupTerms_iff]
        exact List.mem_append_left _ (first y h)
      · intro y h
        rw [mem_dedupTerms_iff, List.mem_append, mem_dedupTerms_iff] at h
        rcases h with old | added
        · exact walk y old
        · obtain ⟨v, hv, step⟩ := List.mem_flatMap.mp added
          exact .step (walk v hv) ((valid v y).mp step)

private theorem plus_from_first {g : Graph} {fuel : Nat} {p : Path}
    (ih : ∀ n < fuel + 1, Accurate g n)
    (budget : p.fuel g.length + 2 * g.length + 2 ≤ fuel) (x z : Term) :
    z ∈ evalPlusFuel g (dedupTerms (evalPathFuel g x p fuel)) p fuel ↔
      Plus (Reaches (.ofList g) p) x z := by
  have h := ih fuel (Nat.lt_succ_self _) p (by omega) x
  refine plus_iff (fun n hn => ih n (by omega)) (dedupTerms_nodup _) ?_ ?_ (by omega) z
  · exact fun y hy => (mem_dedupTerms_iff ..).mpr ((h y).mpr hy)
  · exact fun y hy => .first ((h y).mp ((mem_dedupTerms_iff ..).mp hy))

private theorem listFuel_pos (n : Nat) (ps : List Path) : 0 < Path.listFuel n ps := by
  cases ps <;> simp [Path.listFuel]

private theorem seq_iff {g : Graph} {fuel : Nat} (ih : ∀ n < fuel, Accurate g n)
    (starts : List Term) (ps : List Path) (budget : Path.listFuel g.length ps ≤ fuel)
    (z : Term) : z ∈ evalSeqFuel g starts ps fuel ↔ ∃ x ∈ starts, Sequence (.ofList g) ps x z := by
  induction ps generalizing fuel starts with
  | nil =>
    cases fuel with
    | zero => simp [Path.listFuel] at budget
    | succ n => simp [evalSeqFuel, mem_dedupTerms_iff, Sequence]
  | cons p ps rec =>
    rw [Path.listFuel] at budget
    cases fuel with
    | zero => omega
    | succ n =>
      rw [evalSeqFuel, rec (fun m hm => ih m (by omega)) _ (by omega)]
      simp only [mem_dedupTerms_iff, List.mem_flatMap, Sequence,
        ih n (Nat.lt_succ_self _) p (by omega)]
      constructor
      · rintro ⟨y, ⟨x, hx, edge⟩, rest⟩
        exact ⟨x, hx, y, edge, rest⟩
      · rintro ⟨x, hx, y, edge, rest⟩
        exact ⟨y, ⟨x, hx, edge⟩, rest⟩

private theorem alt_iff {g : Graph} {fuel : Nat} (ih : ∀ n < fuel, Accurate g n)
    (x : Term) (ps : List Path) (budget : Path.listFuel g.length ps ≤ fuel)
    (z : Term) : z ∈ evalAltFuel g x ps fuel ↔ Spec.Alternative (.ofList g) ps x z := by
  have enough (p : Path) (hp : p ∈ ps) : p.fuel g.length < Path.listFuel g.length ps := by
    clear budget
    induction ps with
    | nil => contradiction
    | cons q ps rec =>
      rw [Path.listFuel]
      rcases List.mem_cons.mp hp with rfl | h
      · omega
      · have := rec h; omega
  cases fuel with
  | zero => have := listFuel_pos g.length ps; omega
  | succ n =>
    rw [evalAltFuel, mem_dedupTerms_iff, List.mem_flatMap, alternative_iff]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    have := enough p hp
    exact ih n (Nat.lt_succ_self _) p (by omega) x z

private theorem fuel_accurate (g : Graph) (fuel : Nat) : Accurate g fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro p budget x y
    cases fuel with
    | zero =>
      cases p with
      | inverse q => cases q <;> simp [Path.fuel] at budget
      | _ => simp [Path.fuel] at budget
    | succ n =>
      have exactNext := ih n (Nat.lt_succ_self _)
      cases p with
      | pred i =>
        rw [evalPathFuel, Reaches]
        exact mem_objectsOfTerm_iff ..
      | inverse q =>
        have lower := fuel_invert g.length q
        cases q with
        | pred i =>
          rw [evalPathFuel, Reaches, Reaches]
          exact mem_subjectsOf_iff ..
        | _ =>
          rw [Path.fuel] at budget
          rw [evalPathFuel, Reaches]
          exact (exactNext _ (Nat.le_trans lower (Nat.le_of_succ_le_succ budget)) x y).trans
            (Path.invert_iff ..)
          all_goals simp
      | seq ps =>
        rw [Path.fuel] at budget
        rw [evalPathFuel, Reaches, seq_iff (fun m hm => ih m (by omega)) _ _ (by omega)]
        simp
      | alt ps =>
        rw [Path.fuel] at budget
        rw [evalPathFuel, Reaches]
        exact alt_iff (fun m hm => ih m (by omega)) _ _ (by omega) _
      | zeroOrOne p =>
        rw [Path.fuel] at budget
        rw [evalPathFuel, mem_dedupTerms_iff, List.mem_cons, Reaches,
          exactNext p (by omega), eq_comm (a := y)]
      | zeroOrMore p =>
        rw [Path.fuel] at budget
        rw [evalPathFuel, mem_dedupTerms_iff, List.mem_cons, Reaches,
          plus_from_first ih (p := p) (by omega), eq_comm (a := y)]
      | oneOrMore p =>
        rw [Path.fuel] at budget
        rw [evalPathFuel, mem_dedupTerms_iff, Reaches]
        exact plus_from_first ih (by omega) x y

/-- The full path relation is decided at any fuel at least the structural bound.
The result concerns membership. The order and multiplicity of the rows are immaterial. -/
theorem evalPathFuel_iff (g : Graph) (x : Term) (p : Path) (y : Term) {fuel : Nat}
    (h : p.fuel g.length ≤ fuel) :
    y ∈ evalPathFuel g x p fuel ↔ Reaches (.ofList g) p x y :=
  fuel_accurate g fuel p h x y

theorem evalPath_iff (g : Graph) (x : Term) (p : Path) (y : Term) :
    y ∈ evalPath g x p ↔ Reaches (.ofList g) p x y :=
  (mem_dedupTerms_iff ..).trans (evalPathFuel_iff g x p y (Nat.le_refl _))

theorem evalPathIx_iff {ix : DataIndex} {g : Graph} (h : ix.Coherent g) (x : Term) (p : Path)
    (y : Term) : y ∈ evalPathIx ix g x p ↔ Reaches (.ofList g) p x y := by
  rw [evalPathIx_eq h, evalPath_iff]

theorem mem_evalPath_congr {g h : Graph} (same : GraphDen.ofList g = .ofList h)
    (x : Term) (p : Path) (y : Term) :
    y ∈ evalPath g x p ↔ y ∈ evalPath h x p := by
  rw [evalPath_iff, evalPath_iff, same]

theorem evalPath_nodup (g : Graph) (x : Term) (p : Path) : (evalPath g x p).Nodup :=
  dedupTerms_nodup _

/-- Any two enumerations of a graph yield the same value nodes with
no repetitions, even if the two traversals need different fuel. -/
theorem evalPath_perm {g h : Graph} (same : GraphDen.ofList g = .ofList h)
    (x : Term) (p : Path) : (evalPath g x p).Perm (evalPath h x p) :=
  (List.perm_ext_iff_of_nodup (evalPath_nodup ..) (evalPath_nodup ..)).mpr
    (mem_evalPath_congr same x p)

/-! ## Core value nodes and cardinality -/

/-- The two extra sources of values in SHACL 1.2 are absent. -/
structure CoreProperty (s : Shape) (p : Path) : Prop where
  property : s.isProperty = true
  path : s.path = some p
  values : s.valuesExpr = none
  fallback : s.defaultValue = none

theorem mem_coreValues_iff {env : ValidationEnv} {g : Graph} {s : Shape} {p : Path}
    (ix : env.dataIx.Coherent g) (core : CoreProperty s p) (x y : Term) :
    y ∈ valueNodes env g x s ↔ Reaches (.ofList g) p x y := by
  have noDefault (xs : List Term) : (if xs.isEmpty then [] else xs) = xs := by
    cases xs <;> rfl
  simp only [valueNodes, core.property, core.path, core.values, core.fallback,
    ↓reduceIte, List.append_nil, noDefault, mem_dedupTerms_iff, evalPathIx_iff ix]

/-- Even with different coherent indices, the count and the set of
Core property values are unchanged by reordering or repeating triples. -/
theorem coreValues_perm {env env' : ValidationEnv} {g h : Graph} {s : Shape} {p : Path}
    (same : GraphDen.ofList g = .ofList h)
    (ix : env.dataIx.Coherent g) (ix' : env'.dataIx.Coherent h) (core : CoreProperty s p) (x : Term) :
    (valueNodes env g x s).Perm (valueNodes env' h x s) := by
  apply (List.perm_ext_iff_of_nodup (valueNodes_nodup ..) (valueNodes_nodup ..)).mpr
  intro y
  rw [mem_coreValues_iff ix core, mem_coreValues_iff ix' core, same]

private theorem atLeast_iff (n : Nat) {values : Term → Prop} {xs : List Term}
    (nd : xs.Nodup) (exactly : ∀ v, v ∈ xs ↔ values v) :
    AtLeast n values ↔ n ≤ xs.length := by
  induction n generalizing xs values with
  | zero => simp [AtLeast]
  | succ n ih =>
    have remove (v : Term) :
        AtLeast n (fun w => w ≠ v ∧ values w) ↔ n ≤ (xs.erase v).length := by
      apply ih (nd.erase v)
      intro w
      rw [nd.mem_erase_iff, exactly]
    rw [AtLeast]
    constructor
    · rintro ⟨v, hv, rest⟩
      have mem := (exactly v).mpr hv
      have h := (remove v).mp rest
      rw [List.length_erase_of_mem mem] at h
      have pos := List.length_pos_of_mem mem
      omega
    · intro enough
      cases xs with
      | nil => simp at enough
      | cons v vs =>
        refine ⟨v, (exactly v).mp List.mem_cons_self, (remove v).mpr ?_⟩
        simpa using enough

theorem minCount_iff {env : ValidationEnv} {g : Graph} {s : Shape} {p : Path}
    (ix : env.dataIx.Coherent g) (core : CoreProperty s p) (sg : List Shape) (x : Term) (n : Nat) :
    evalAggregateNonRec env g sg x s (valueNodes env g x s) (.minCount n) = [] ↔
      AtLeast n (Reaches (.ofList g) p x) := by
  rw [evalAggregateNonRec_eq_nil_iff]
  exact (atLeast_iff n (valueNodes_nodup ..) (mem_coreValues_iff ix core x)).symm

theorem maxCount_iff {env : ValidationEnv} {g : Graph} {s : Shape} {p : Path}
    (ix : env.dataIx.Coherent g) (core : CoreProperty s p) (sg : List Shape) (x : Term) (n : Nat) :
    evalAggregateNonRec env g sg x s (valueNodes env g x s) (.maxCount n) = [] ↔
      ¬ AtLeast (n + 1) (Reaches (.ofList g) p x) := by
  rw [evalAggregateNonRec_eq_nil_iff, FocusSatisfies,
    atLeast_iff (n + 1) (valueNodes_nodup ..) (mem_coreValues_iff ix core x)]
  omega

/-! ## Equality and closed-shape reports -/

/-- §4.5.1. The equality component produces no violations exactly when
the property values and the comparison values form the same set. -/
theorem equals_iff {env : ValidationEnv} {g : Graph} {s : Shape} {p : Path}
    (ix : env.dataIx.Coherent g) (core : CoreProperty s p) (sg : List Shape) (x : Term) (q : Path) :
    evalAggregateNonRec env g sg x s (valueNodes env g x s) (.equals q) = [] ↔
      ∀ y, Reaches (.ofList g) p x y ↔ Reaches (.ofList g) q x y := by
  rw [evalAggregateNonRec_eq_nil_iff, FocusSatisfies]
  simp only [mem_coreValues_iff ix core, evalPath_iff, same_iff, exists_eq_right]
  exact ⟨fun h y => ⟨h.1 y, h.2 y⟩, fun h => ⟨fun y => (h y).mp, fun y => (h y).mpr⟩⟩

/-- The comparison graph and the list of value nodes may each be
enumerated differently without changing the multiset of results. -/
theorem equals_perm {g h : Graph} (same : GraphDen.ofList g = .ofList h)
    {vs ws : List Term} (perm : vs.Perm ws)
    (env : ValidationEnv) (sg : List Shape) (x : Term) (s : Shape) (p : Path) :
    (evalAggregateNonRec env g sg x s vs (.equals p)).Perm
      (evalAggregateNonRec env h sg x s ws (.equals p)) := by
  have other := evalPath_perm same x p
  have eq (v : Term) : termMem v vs = termMem v ws := perm.any_eq
  have eq' (v : Term) : termMem v (evalPath g x p) = termMem v (evalPath h x p) := other.any_eq
  simp only [evalAggregateNonRec, eq, eq']
  exact (perm.filterMap _).append (other.filterMap _)

/-- §4.8.1. The report counts forbidden triples once each. Distinct
triples can legitimately produce results with identical visible fields. -/
theorem closedViolations_perm {g h : Graph} (same : GraphDen.ofList g = .ofList h)
    {vs ws : List Term} (perm : vs.Perm ws) (x : Term) (s : Shape)
    (cc : Constraint) (allowed : Subject → List WfIri) :
    (closedViolations g x s cc vs allowed).Perm (closedViolations h x s cc ws allowed) := by
  refine List.Perm.trans (l₂ := closedViolations g x s cc ws allowed) ?_ ?_
  · exact perm.flatMap_right _
  clear perm
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    unfold closedViolations at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons]
    refine List.Perm.append ?_ ih
    cases hw : w.toSubject? with
    | none => exact .nil
    | some subj =>
      have triples : (closedTriples g subj (allowed subj)).Perm
          (closedTriples h subj (allowed subj)) := by
        apply (List.perm_ext_iff_of_nodup (closedTriples_nodup ..) (closedTriples_nodup ..)).mpr
        intro t
        rw [mem_closedTriples_iff, mem_closedTriples_iff, same]
      exact triples.map _

#print axioms equals_iff
#print axioms equals_perm
#print axioms closedViolations_perm
#print axioms Path.invert_iff
#print axioms evalPathFuel_iff
#print axioms evalPath_iff
#print axioms evalPathIx_iff
#print axioms evalPath_nodup
#print axioms evalPath_perm
#print axioms mem_coreValues_iff
#print axioms coreValues_perm
#print axioms minCount_iff
#print axioms maxCount_iff

namespace PathRegression

private def a : WfIri := ⟨"urn:a", rfl⟩
private def b : WfIri := ⟨"urn:b", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def loop : Triple := ⟨.iri a, p, .iri a⟩
private def long : Path := .seq (List.replicate 50 (.pred p))

-- The old budget depended only on data size. Duplicating the same edge
-- could make a missing value appear at the fiftieth step.
#guard evalPathFuel [loop] (.iri a) long (1 + 50) == []
#guard evalPathFuel [loop, loop] (.iri a) long (2 + 50) == [.iri a]
#guard evalPath [loop] (.iri a) long == [.iri a]
#guard evalPathIx (DataIndex.ofGraph [loop]) [loop] (.iri a) long == [.iri a]

private def repeated : Graph := [loop, loop]
private def two : Graph := [loop, loop, ⟨.iri a, p, .iri b⟩]
private def shape : Shape := {
  id := "urn:shape", isProperty := true, path := some (.pred q), targets := [],
  severity := .violation, message := none, constraints := [], propertyRefs := [] }

-- The comparison side of sh:equals sees a set, including for a single edge.
private def results (g : Graph) (cc : Constraint) (vs : List Term) :=
  evalAggregateNonRec {} g [] (.iri a) shape vs cc

#guard (results repeated (.equals (.pred p)) []).length == 1
#guard (results two (.equals (.pred p)) []).length == 2
#guard (results repeated (.closed []) [.iri a]).length == 1
#guard (results two (.closed []) [.iri a]).length == 2
#guard (results repeated (.closed [p]) [.iri a]).isEmpty
#guard evalPath repeated (.iri a) (.inverse (.pred p)) == [.iri a]

-- Different forbidden triples can produce identical visible fields.
-- A final pass removing equal validation results would lose one of them.
#guard (results [loop, ⟨.iri b, p, .iri a⟩] (.closed []) [.iri a, .iri b]).length == 2

-- Converse of composition reverses the order, even inside a closure.
private def chain : Graph := [⟨.iri a, p, .iri b⟩, ⟨.iri b, q, .literal (Literal.string "end")⟩]
#guard evalPath chain (.literal (Literal.string "end"))
  (.inverse (.oneOrMore (.seq [.pred p, .pred q]))) == [.iri a]

end PathRegression

end L4Factoidal.SHACL
