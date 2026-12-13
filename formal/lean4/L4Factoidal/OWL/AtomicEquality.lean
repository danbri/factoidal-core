/-
OWL 2 Direct Semantics §2.3.6 Table 10 and §2.5, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

An exact test for SameIndividual and DifferentIndividuals consequences of
a satisfiable graph in the AtomicDirect fragment. The two semantic questions
are independent. In particular, distinct names need not denote distinct
individuals.

The essential restriction is on the other axioms. Every nonempty atomic
class can be made universal and every role total while preserving this
fragment. Disjoint classes, functionality or number restrictions would
invalidate that construction. Extending AtomicGraph.Logical requires a new
case in the model proof below.
-/
import L4Factoidal.OWL.AtomicGraphRefinement

namespace L4Factoidal.OWL.AtomicEquality
open L4Factoidal.RDF AtomicDirect AtomicGraph

def Forces (g : GraphDen) (ax : Axiom) : Prop :=
  ∀ (δ : Type) (I : Interp δ) (σ : Ind → δ), Model I σ g → axiomHolds I σ ax

def FiniteForces (g : GraphDen) (ax : Axiom) : Prop :=
  ∀ (n : Nat) (I : Interp (Fin (n + 1))) (σ : Ind → Fin (n + 1)),
    Model I σ g → axiomHolds I σ ax

section Model

variable {δ : Type} {I : Interp δ} {σ : Ind → δ} {g : GraphDen}

private def expanded (n : Nat) (I : Interp δ) : Interp (Fin (n+1)) where
  concept c _ := ∃ x, I.concept c x
  role _ _ _ := True

private theorem expanded_class {n : Nat} (w : δ) (c : AtomicClass) (a : Fin (n+1)) :
    classHolds (expanded n I) c a ↔ ∃ x, classHolds I c x := by
  cases c with
  | named => rfl
  | thing => exact ⟨fun _ => ⟨w, trivial⟩, fun _ => trivial⟩
  | nothing => simp [classHolds]

/-- Starting with any model, the identity constraints are the only
obstacles to realising a chosen assignment of individual names. -/
private theorem realise {n : Nat} (model : Model I σ g) (ρ : Ind → Fin (n+1))
    (equal : ∀ a b, Logical g (.same a b) → ρ a = ρ b)
    (unequal : ∀ a b, Logical g (.different a b) → ρ a ≠ ρ b) :
    Model (expanded n I) ρ g := by
  intro ax h
  have valid := model ax h
  have lift := expanded_class (n := n) (I := I) (σ "")
  cases h with
  | same h l r => exact equal _ _ (.same h l r)
  | different h l r => exact unequal _ _ (.different h l r)
  | equivalent =>
    intro a
    rw [lift, lift]
    exact exists_congr fun x => valid x
  | subClass =>
    intro a ha
    obtain ⟨x, hx⟩ := (lift _ _).mp ha
    exact (lift _ _).mpr ⟨x, valid x hx⟩
  | classAssertion => exact (lift _ _).mpr ⟨_, valid⟩
  | subClassSome =>
    intro a ha
    obtain ⟨x, hx⟩ := (lift _ _).mp ha
    obtain ⟨y, _, hy⟩ := valid x hx
    exact ⟨0, trivial, (lift _ _).mpr ⟨y, hy⟩⟩
  | assertSome =>
    obtain ⟨y, _, hy⟩ := valid
    exact ⟨0, trivial, (lift _ _).mpr ⟨y, hy⟩⟩
  | transitive => exact fun _ _ _ _ _ => trivial

end Model

/-! ## Finite presentations of the identity axioms -/

private def pair (p : WfIri) : Triple → Option (Ind × Ind)
  | ⟨.iri a, q, .iri b⟩ =>
    if q = p ∧ reserved a = false ∧ reserved b = false then some (a.val,b.val) else none
  | _ => none

private theorem pair_iff {p : WfIri} {t : Triple} {a b : Ind} :
    pair p t = some (a,b) ↔
      ∃ i j : WfIri, t = ⟨.iri i, p, .iri j⟩ ∧ reserved i = false ∧ reserved j = false ∧
        i.val = a ∧ j.val = b := by
  obtain ⟨s,q,o⟩ := t
  cases s <;> cases o <;> simp [pair, and_assoc]

theorem same_iff {g : Graph} {a b : Ind} :
    (a,b) ∈ g.filterMap (pair sameAs) ↔ Logical (.ofList g) (.same a b) := by
  constructor
  · intro h
    obtain ⟨t, ht, hit⟩ := List.mem_filterMap.mp h
    obtain ⟨i,j,rfl,hi,hj,rfl,rfl⟩ := pair_iff.mp hit
    exact .same ht hi hj
  · intro h
    cases h with
    | same ht hi hj =>
      exact List.mem_filterMap.mpr ⟨_,ht,pair_iff.mpr ⟨_,_,rfl,hi,hj,rfl,rfl⟩⟩

theorem different_iff {g : Graph} {a b : Ind} :
    (a,b) ∈ g.filterMap (pair differentFrom) ↔ Logical (.ofList g) (.different a b) := by
  constructor
  · intro h
    obtain ⟨t, ht, hit⟩ := List.mem_filterMap.mp h
    obtain ⟨i,j,rfl,hi,hj,rfl,rfl⟩ := pair_iff.mp hit
    exact .different ht hi hj
  · intro h
    cases h with
    | different ht hi hj =>
      exact List.mem_filterMap.mpr ⟨_,ht,pair_iff.mpr ⟨_,_,rfl,hi,hj,rfl,rfl⟩⟩

/-- Only the endpoints of inequalities and the two queried names need
distinct representatives. All other labels may go to the fallback element. -/
theorem realiseFinite {g : Graph} (sat : AtomicGraph.Satisfiable (.ofList g))
    (ρ : Ind → Ind) (x y : Ind)
    (equal : ∀ a b, Logical (.ofList g) (.same a b) → ρ a = ρ b)
    (unequal : ∀ a b, Logical (.ofList g) (.different a b) → ρ a ≠ ρ b) :
    ∃ (n : Nat) (I : Interp (Fin (n + 1))) (σ : Ind → Fin (n + 1)),
      Model I σ (.ofList g) ∧ (σ x = σ y ↔ ρ x = ρ y) := by
  obtain ⟨δ,I,σ,model⟩ := sat
  let endpoints := (g.filterMap (pair differentFrom)).flatMap (fun p => [p.1, p.2])
  let names := (x :: y :: endpoints).map ρ
  let label := fun a => (⟨names.idxOf (ρ a), Nat.lt_succ_of_le List.idxOf_le_length⟩ :
    Fin (names.length + 1))
  have exactOn (a b : Ind) (ha : a ∈ x :: y :: endpoints) (hb : b ∈ x :: y :: endpoints)
      (he : label a = label b) : ρ a = ρ b := by
    have h : names.idxOf (ρ a) = names.idxOf (ρ b) := congrArg Fin.val he
    have ma : ρ a ∈ names := List.mem_map_of_mem ha
    have mb : ρ b ∈ names := List.mem_map_of_mem hb
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem ma),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem mb)]
    simp only [h]
  have congr (a b : Ind) (eq : ρ a = ρ b) : label a = label b := by
    apply Fin.ext
    exact congrArg names.idxOf eq
  refine ⟨names.length, expanded names.length I, label,
    realise model label (fun a b e => congr a b (equal a b e)) ?_,
    ⟨exactOn x y (by simp) (by simp), congr x y⟩⟩
  intro a b edge eq
  have mem := different_iff.mpr edge
  apply unequal a b edge
  refine exactOn a b ?_ ?_ eq
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨(a,b),mem,by simp⟩))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨(a,b),mem,by simp⟩))

/-! ## Representatives for equivalence classes -/

private def merge (a b x : Ind) : Ind := if x = a then b else x

private def applyPairs (rs : List (Ind × Ind)) (x : Ind) : Ind :=
  rs.foldr (fun p => merge p.1 p.2) x

private def unify (eqs : List (Ind × Ind)) : List (Ind × Ind) :=
  eqs.foldr (fun p rs => (applyPairs rs p.1, applyPairs rs p.2) :: rs) []

private theorem merge_eq (a b : Ind) : merge a b a = merge a b b := by
  simp [merge]

private theorem merge_preserves {δ : Type} {σ : Ind → δ} {a b : Ind}
    (eq : σ a = σ b) (x : Ind) : σ (merge a b x) = σ x := by
  unfold merge
  split
  · subst x; exact eq.symm
  · rfl

private theorem unify_equal {a b : Ind} {eqs : List (Ind × Ind)} (h : (a,b) ∈ eqs) :
    applyPairs (unify eqs) a = applyPairs (unify eqs) b := by
  induction eqs with
  | nil => contradiction
  | cons p l ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · exact merge_eq (applyPairs (unify l) a) (applyPairs (unify l) b)
    · exact congrArg (merge _ _) (ih hl)

private theorem unify_preserves {δ : Type} {σ : Ind → δ} {eqs : List (Ind × Ind)}
    (eq : ∀ a b, (a,b) ∈ eqs → σ a = σ b) (x : Ind) : σ (applyPairs (unify eqs) x) = σ x := by
  induction eqs generalizing x with
  | nil => rfl
  | cons p l ih =>
    have tail := ih (fun a b h => eq a b (List.mem_cons_of_mem _ h))
    have same : σ (applyPairs (unify l) p.1) = σ (applyPairs (unify l) p.2) := by
      rw [tail, tail]
      exact eq _ _ List.mem_cons_self
    exact (merge_preserves same _).trans (tail x)

structure Index where
  rewrites : List (Ind × Ind)
  apart : List (Ind × Ind)

def index (g : Graph) : Index :=
  ⟨unify (g.filterMap (pair sameAs)), g.filterMap (pair differentFrom)⟩

def Index.rep (r : Index) (x : Ind) := applyPairs r.rewrites x

def Index.same (r : Index) (x y : Ind) : Bool := r.rep x == r.rep y

/-- Try identifying the two components. A witnessed inequality that
would become reflexive rules out that identification. -/
def Index.different (r : Index) (x y : Ind) : Bool :=
  let f := merge (r.rep x) (r.rep y)
  r.apart.any fun p => f (r.rep p.1) == f (r.rep p.2)

theorem rep_sound {g : Graph} {δ : Type} {I : Interp δ} {σ : Ind → δ}
    (model : Model I σ (.ofList g)) (x : Ind) : σ ((index g).rep x) = σ x :=
  unify_preserves (fun _ _ h => model _ (same_iff.mp h)) x

theorem same_sound {g : Graph} {x y : Ind} (h : (index g).same x y = true) :
    Forces (.ofList g) (.same x y) := by
  intro δ I σ model
  exact (rep_sound model x).symm.trans ((congrArg σ (eq_of_beq h)).trans (rep_sound model y))

theorem different_sound {g : Graph} {x y : Ind} (h : (index g).different x y = true) :
    Forces (.ofList g) (.different x y) := by
  intro δ I σ model eq
  obtain ⟨⟨a,b⟩, hab, same⟩ := List.any_eq_true.mp h
  have collapse : σ ((index g).rep x) = σ ((index g).rep y) :=
    (rep_sound model x).trans (eq.trans (rep_sound model y).symm)
  have contradiction := congrArg σ (eq_of_beq same)
  simp only [merge_preserves collapse, rep_sound model] at contradiction
  exact model _ (different_iff.mp hab) contradiction

theorem same_finite {g : Graph} (sat : AtomicGraph.Satisfiable (.ofList g)) (x y : Ind)
    (forced : FiniteForces (.ofList g) (.same x y)) : (index g).same x y = true := by
  obtain ⟨δ,I,σ,model⟩ := sat
  obtain ⟨n,J,τ,copy,key⟩ := realiseFinite ⟨δ,I,σ,model⟩ (index g).rep x y
    (fun _ _ edge => unify_equal (same_iff.mpr edge))
    (fun a b edge e => model _ edge
      ((rep_sound model a).symm.trans ((congrArg σ e).trans (rep_sound model b))))
  exact beq_iff_eq.mpr (key.mp (forced n J τ copy))

theorem different_finite {g : Graph} (sat : AtomicGraph.Satisfiable (.ofList g)) (x y : Ind)
    (forced : FiniteForces (.ofList g) (.different x y)) : (index g).different x y = true := by
  apply Classical.byContradiction
  intro none
  let f := merge ((index g).rep x) ((index g).rep y)
  obtain ⟨n,J,τ,copy,key⟩ := realiseFinite sat (fun a => f ((index g).rep a)) x y
    (fun _ _ edge => congrArg f (unify_equal (same_iff.mpr edge)))
    (fun a b edge e => none (List.any_eq_true.mpr
      ⟨(a,b),different_iff.mpr edge, beq_iff_eq.mpr e⟩))
  exact forced n J τ copy (key.mpr (merge_eq _ _))

theorem same_exact {g : Graph} (sat : AtomicGraph.Satisfiable (.ofList g)) (x y : Ind) :
    (index g).same x y = true ↔ Forces (.ofList g) (.same x y) :=
  ⟨same_sound, fun h => same_finite sat x y (fun _ => h _)⟩

theorem different_exact {g : Graph} (sat : AtomicGraph.Satisfiable (.ofList g)) (x y : Ind) :
    (index g).different x y = true ↔ Forces (.ofList g) (.different x y) :=
  ⟨different_sound, fun h => different_finite sat x y (fun _ => h _)⟩

def refutes (premise goal : Graph) : Bool :=
  let r := index premise
  (goal.filterMap (pair sameAs)).any (fun p => !r.same p.1 p.2) ||
  (goal.filterMap (pair differentFrom)).any (fun p => !r.different p.1 p.2)

/-- One failed identity test suffices, even in a conjunction of goals.
The premise needs a checked model before this rule can apply. -/
theorem refutes_finite {g h : Graph} (sat : AtomicGraph.Satisfiable (.ofList g))
    (failed : refutes g h = true) :
    ∃ (n : Nat) (I : Interp (Fin (n + 1))) (σ : Ind → Fin (n + 1)),
      Model I σ (.ofList g) ∧ ¬ Model I σ (.ofList h) := by
  apply Classical.byContradiction
  intro none
  have force (ax) (edge : Logical (.ofList h) ax) : FiniteForces (.ofList g) ax := by
    intro n I σ model
    apply Classical.byContradiction
    intro fail
    exact none ⟨n,I,σ,model,fun entails => fail (entails ax edge)⟩
  rcases Bool.or_eq_true_iff.mp failed with bad | bad
  · obtain ⟨⟨a,b⟩,mem,ne⟩ := List.any_eq_true.mp bad
    have eq := same_finite sat a b (force _ (same_iff.mp mem))
    simp [eq] at ne
  · obtain ⟨⟨a,b⟩,mem,ne⟩ := List.any_eq_true.mp bad
    have eq := different_finite sat a b (force _ (different_iff.mp mem))
    simp [eq] at ne

theorem refutes_sound {g h : Graph} (sat : AtomicDirect.Satisfiable g)
    (failed : refutes g h = true) : ¬ AtomicModel.Entails g h := by
  obtain ⟨n,I,σ,model,miss⟩ := refutes_finite ((satisfiable_iff g).mp sat) failed
  intro ent
  exact miss ((entails_iff g h).mp ent _ I σ model)

#print axioms same_exact
#print axioms different_exact
#print axioms refutes_finite

end L4Factoidal.OWL.AtomicEquality
