/-
Finite search for contradictions at an object. OWL 2 Direct Semantics,
Tables 4, 5 and 10. The search admits only a fully justified refutation.
A fuel, size or branching limit may leave a question open.
-/
import L4Factoidal.OWL.DirectImplications
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.ImpliedClash
open L4Factoidal.RDF Struct Struct.Structural

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom} {x : Obj}

private def known (cs : List ClassExpr) (c : ClassExpr) := cs.any (sameClass c)

private def expand : ClassExpr → List ClassExpr
  | .intersection cs => cs
  | .complement (.union cs) => cs.map .complement
  | .complement (.complement a) => [a]
  | .complement (.maxCard n p q) => [.minCard (n+1) p q]
  | .complement (.minCard (n+1) p q) => [.maxCard n p q]
  | .complement (.dataMaxCard n p q) => [.dataMinCard (n+1) p q]
  | .complement (.dataMinCard (n+1) p q) => [.dataMaxCard n p q]
  | _ => []

private def consequences (c : ClassExpr) : Axiom → List ClassExpr
  | .subClassOf _ a b => if sameClass c a then [b] else []
  | .equivalentClasses _ cs => if known cs c then cs else []
  | _ => []

private theorem consequence {c d : ClassExpr} (h : d ∈ expand c ++ xs.flatMap (consequences c)) :
    DS.Implies (fun a => a ∈ xs) c d := by
  rcases List.mem_append.mp h with h | h
  · unfold expand at h
    split at h
    · exact .conjunct h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact .notUnion ha
    · cases List.mem_singleton.mp h
      exact .doubleNeg _
    · cases List.mem_singleton.mp h
      exact .notUpper
    · cases List.mem_singleton.mp h
      exact .notLower
    · cases List.mem_singleton.mp h
      exact .notDataUpper
    · cases List.mem_singleton.mp h
      exact .notDataLower
    · contradiction
  · obtain ⟨ax,mem,h⟩ := List.mem_flatMap.mp h
    unfold consequences at h
    split at h
    · split at h
      · rename_i eq
        cases List.mem_singleton.mp h
        exact .trans (.identity ((sameClass_iff ..).mp eq)) (.sub mem)
      · contradiction
    · split at h
      · rename_i hit
        obtain ⟨a,ha,eq⟩ := List.any_eq_true.mp hit
        exact .trans (.identity ((sameClass_iff ..).mp eq)) (.equivalent mem ha h)
      · contradiction
    · contradiction

/-- Process a class only once up to structural identity. The queue
may finish early, including in the presence of cycles. -/
private def close (xs : List Axiom) : Nat → List ClassExpr → List ClassExpr → List ClassExpr
  | 0, seen, _ | _, seen, [] => seen
  | k+1, seen, c :: todo =>
    if known seen c then close xs k seen todo
    else close xs k (c :: seen) (todo ++ (expand c ++ xs.flatMap (consequences c)))

private abbrev AllAt (I : DS.Interpretation v Obj Data) (x : Obj) (cs : List ClassExpr) :=
  ∀ a ∈ cs, I.expr a x

private theorem close_sound (sat : I.Satisfies fun a => a ∈ xs) (k : Nat)
    {seen todo : List ClassExpr} (hs : AllAt I x seen) (ht : AllAt I x todo) :
    AllAt I x (close xs k seen todo) := by
  induction k generalizing seen todo with
  | zero => exact hs
  | succ k ih =>
    cases todo with
    | nil => exact hs
    | cons c todo =>
      have mem := ht c (List.mem_cons_self ..)
      rw [close]
      split
      · exact ih hs (fun a h => ht a (List.mem_cons_of_mem _ h))
      · apply ih
        · exact List.forall_mem_cons.mpr ⟨mem,hs⟩
        · intro d hd
          rcases List.mem_append.mp hd with h | h
          · exact ht d (List.mem_cons_of_mem _ h)
          · exact (consequence h).preserves sat mem

/-! Bounds on the number of distinct successors. The property kind and
orientation must agree. A qualified lower bound implies an unqualified
one. A qualified upper bound cannot be used in this direction. -/
private abbrev Property := Sum ObjPropExpr WfIri

private def lower : ClassExpr → Option (Property × Nat)
  | .minCard k p _ | .exactCard k p _ => some (.inl p,k)
  | .dataMinCard k p _ | .dataExactCard k p _ => some (.inr p,k)
  | .someValuesFrom p _ => some (.inl p,1)
  | _ => none

private def upper : ClassExpr → Option (Property × Nat)
  | .maxCard k p none | .exactCard k p none => some (.inl p,k)
  | .dataMaxCard k p none | .dataExactCard k p none => some (.inr p,k)
  | _ => none

private def enough (I : DS.Interpretation v Obj Data) (x : Obj) (k : Nat) : Property → Prop
  | .inl p => Direct.AtLeast k (I.op p x)
  | .inr p => Direct.AtLeast k (I.dp p x)

private theorem lower_sound {a : ClassExpr} {p : Property} {k : Nat}
    (mem : I.expr a x) (h : lower a = some (p,k)) : enough I x k p := by
  unfold lower at h
  split at h <;> cases h <;> rw [DS.Interpretation.expr] at mem
  · exact mem.weaken (Nat.le_refl _) (fun _ ok => ok.1)
  · exact mem.1.weaken (Nat.le_refl _) (fun _ ok => ok.1)
  · exact mem.weaken (Nat.le_refl _) (fun _ ok => ok.1)
  · exact mem.1.weaken (Nat.le_refl _) (fun _ ok => ok.1)
  · obtain ⟨y,edge,_⟩ := mem
    exact ⟨fun _ => y,fun i j _ => Subsingleton.elim i j,fun _ => edge⟩

private theorem upper_sound {a : ClassExpr} {p : Property} {k : Nat}
    (mem : I.expr a x) (h : upper a = some (p,k)) : ¬ enough I x (k+1) p := by
  unfold upper at h
  split at h <;> cases h <;> rw [DS.Interpretation.expr] at mem
  all_goals
    intro bad
    rw [enough] at bad
    first | apply mem.2 | apply mem
    exact bad.weaken (Nat.le_refl _) (fun _ ok => ⟨ok,by simp⟩)

private def exceeds (cs : List ClassExpr) (a : ClassExpr) : Bool :=
  match lower a with
  | none => false
  | some (p,k) => cs.any fun b =>
    match upper b with
    | none => false
    | some (q,l) => decide (p = q ∧ l < k)

private theorem exceeds_sound {cs : List ClassExpr} {a : ClassExpr}
    (all : AllAt I x cs) (mem : I.expr a x) (hit : exceeds cs a = true) : False := by
  unfold exceeds at hit
  split at hit
  · contradiction
  · rename_i p k lo
    obtain ⟨b,hb,bad⟩ := List.any_eq_true.mp hit
    split at bad
    · contradiction
    · rename_i q l hi
      obtain ⟨rfl,lt⟩ := of_decide_eq_true bad
      have many := lower_sound mem lo
      apply upper_sound (all b hb) hi
      cases p <;> rw [enough] at many ⊢ <;> exact many.weaken lt (fun _ h => h)


private def clash (cs : List ClassExpr) : Bool :=
  cs.any fun c =>
    match c with
    | .cls name => name == DS.nothing
    | .complement d => known cs d
    | _ => exceeds cs c

private theorem clash_sound {cs : List ClassExpr}
    (all : AllAt I x cs) (hit : clash cs = true) : False := by
  obtain ⟨a,ha,bad⟩ := List.any_eq_true.mp hit
  have mem := all a ha
  split at bad
  · rw [beq_iff_eq] at bad
    subst_vars
    rw [DS.Interpretation.expr] at mem
    exact I.nothing _ mem
  · obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp bad
    rw [DS.Interpretation.expr, I.expr_congr ((sameClass_iff ..).mp eq)] at mem
    exact mem (all _ hb)
  · exact exceeds_sound all mem bad

private def atMostOne (cs : List ClassExpr) (p : ObjPropExpr) : Bool :=
  cs.any fun a => decide (upper a = some (.inl p, 1))

private def restrictTo (p : ObjPropExpr) (unique : Bool) : ClassExpr → Option ClassExpr
  | .allValuesFrom q d => if p = q then some d else none
  | .someValuesFrom q d => if unique && decide (p = q) then some d else none
  | _ => none

/-- Only the universal constraints on p apply to a chosen p-successor,
unless a bound of one forces all p-witnesses to coincide. -/
private def child (cs : List ClassExpr) (p : ObjPropExpr) (c : ClassExpr) :=
  c :: cs.filterMap (restrictTo p (atMostOne cs p))

private theorem child_sound {cs : List ClassExpr} {p : ObjPropExpr} {c : ClassExpr}
    (all : AllAt I x cs) (someC : I.expr (.someValuesFrom p c) x) :
    ∃ y, AllAt I y (child cs p c) := by
  rw [DS.Interpretation.expr] at someC
  obtain ⟨y,edge,mem⟩ := someC
  refine ⟨y, List.forall_mem_cons.mpr ⟨mem,?_⟩⟩
  intro a ha
  obtain ⟨b,hb,step⟩ := List.mem_filterMap.mp ha
  unfold restrictTo at step
  split at step
  · split at step
    · cases step
      subst_vars
      exact I.along_all (all _ hb) edge
    · contradiction
  · split at step
    · rename_i ok
      cases step
      obtain ⟨one,rfl⟩ := (Bool.and_eq_true _ _).mp ok |>.imp_right of_decide_eq_true
      obtain ⟨u,hu,up⟩ := List.any_eq_true.mp one
      exact I.along_unique (upper_sound (all _ hu) (of_decide_eq_true up)) (all _ hb) edge
    · contradiction
  · contradiction

/-- An existential is refuted when no chosen successor is possible.
For a union each disjunct must fail at the same object. The size and
depth bounds affect search only. -/
private def branch (cs : List ClassExpr) (fails : List ClassExpr → Bool) : ClassExpr → Bool
  | .someValuesFrom p c => fails (child cs p c)
  | .union ds => ds.length ≤ 8 && !(ds.any (known cs)) && ds.all (fun d => fails (d :: cs))
  | _ => false

private def refute (xs : List Axiom) (depth : Nat) (start : List ClassExpr) : Bool :=
  let cs := close xs 64 [] (.cls DS.thing :: start)
  clash cs || match depth with
    | 0 => false
    | k+1 => cs.length ≤ 24 && cs.any (branch cs (refute xs k))

private theorem refute_sound (sat : I.Satisfies fun a => a ∈ xs) (depth : Nat)
    {start : List ClassExpr} (seed : AllAt I x start) (ok : refute xs depth start = true) :
    False := by
  induction depth generalizing x start
  all_goals
    have top : I.expr (.cls DS.thing) x := by rw [DS.Interpretation.expr]; exact I.thing x
    have all := close_sound sat 64 (seen := []) (todo := .cls DS.thing :: start)
      (by simp [AllAt]) (List.forall_mem_cons.mpr ⟨top,seed⟩)
    rw [refute] at ok
    rcases (Bool.or_eq_true _ _).mp ok with hit | search
    · exact clash_sound all hit
  · contradiction
  case succ k ih =>
    obtain ⟨a,ha,h⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp search).2
    have mem := all a ha
    unfold branch at h
    split at h
    · obtain ⟨y, valid⟩ := child_sound all mem
      exact ih valid h
    · rw [DS.Interpretation.expr] at mem
      obtain ⟨d,hd,yes⟩ := mem
      exact ih (List.forall_mem_cons.mpr ⟨yes,all⟩)
        (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 _ hd)
    · contradiction

/-- Consequences of membership in the given classes at a single object.
The object need not be denoted by any individual in the ontology. -/
def consequencesAt (xs : List Axiom) (cs : List ClassExpr) : List ClassExpr :=
  close xs 64 [] (.cls DS.thing :: cs)

theorem consequencesAt_sound (sat : I.Satisfies fun a => a ∈ xs) {cs : List ClassExpr}
    (seed : ∀ c ∈ cs, I.expr c x) : ∀ c ∈ consequencesAt xs cs, I.expr c x := by
  have top : I.expr (.cls DS.thing) x := by rw [DS.Interpretation.expr]; exact I.thing x
  exact close_sound sat 64 (seen := []) (todo := .cls DS.thing :: cs)
    (by simp [AllAt]) (List.forall_mem_cons.mpr ⟨top,seed⟩)

/-- Try to refute joint membership at one object under the current
assignment. A failed search gives no satisfiability result. -/
def checkAt (xs : List Axiom) (depth : Nat) (cs : List ClassExpr) : Bool :=
  refute xs depth cs

theorem checkAt_sound (sat : I.Satisfies fun a => a ∈ xs) {depth : Nat} {cs : List ClassExpr}
    (seed : ∀ c ∈ cs, I.expr c x) (ok : checkAt xs depth cs = true) : False :=
  refute_sound sat depth seed ok

private def facts (i : Individual) : Axiom → Option ClassExpr
  | .classAssertion _ c j => if i = j then some c else none
  | _ => none

private def name : Axiom → Option Individual
  | .classAssertion _ _ i => some i
  | _ => none

/-- The first seed uses nonemptiness of the object domain. Every
other seed contains only assertions for a single individual. -/
def check (xs : List Axiom) : Bool :=
  xs.length ≤ 128 && (refute xs 2 [] ||
    (xs.filterMap name).eraseDups.any (fun i => refute xs 2 (xs.filterMap (facts i))))

theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rw [DS.satisfiable_iff_satisfied]
  rintro ⟨Obj,Data,I,sat⟩
  rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).2 with root | witness
  · obtain ⟨x⟩ := I.objNonempty
    exact refute_sound sat 2 (x := x) (by simp [AllAt]) root
  · obtain ⟨i,_,hit⟩ := List.any_eq_true.mp witness
    apply refute_sound sat 2 (x := I.individual i) _ hit
    intro c hc
    obtain ⟨a,ha,step⟩ := List.mem_filterMap.mp hc
    unfold facts at step
    split at step
    · split at step
      · cases step
        subst_vars
        exact sat _ ha
      · contradiction
    · contradiction

#print axioms consequencesAt_sound
#print axioms checkAt_sound
#print axioms sound
end L4Factoidal.OWL.ImpliedClash
