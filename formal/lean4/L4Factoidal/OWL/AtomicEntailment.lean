/-
Checked positive and negative entailment for the AtomicDirect fragment
(https://github.com/danbri/factoidal/issues/960).

The positive checker works on structural axioms. In particular a declaration
of an annotation property domain is never a subclass or class assertion
(OWL 2 Direct Semantics §1, §2.3 Tables 5 and 10). Every axiom obtained
from the premise has a source witness. For the conclusion we must cover
*every* mapping of *every* triple, including the two supporting triples of
an existential restriction. Finding one permitted reading is insufficient.

This is a sound, incomplete procedure. Unknown includes the case where the
goal is true in the finite model found by search but has no derivation here.
-/
import L4Factoidal.OWL.AtomicEquality

namespace L4Factoidal.OWL.AtomicEntailment

open L4Factoidal.RDF L4Factoidal.OWL.AtomicDirect L4Factoidal.OWL.AtomicModel

/-! ## Atomic subclass and instance closure -/

/-- Extend the known types of one element. For an individual, include its
class assertions under all its entailed aliases. For a subclass goal
the element is arbitrary. -/
private def step (name : Ind → Bool) (known : List AtomicClass) (ax : Axiom) :
    List AtomicClass :=
  match ax with
  | .equivalent c d =>
    if c ∈ known ∧ d ∉ known then d :: known
    else if d ∈ known ∧ c ∉ known then c :: known else known
  | .subClass c d => if c ∈ known ∧ d ∉ known then d :: known else known
  | .classAssertion a d => if name a = true ∧ d ∉ known then d :: known else known
  | _ => known

private def close (axs : List Axiom) (name : Ind → Bool) (known : List AtomicClass) :
    Nat → List AtomicClass
  | 0 => known
  | n+1 =>
    let next := axs.foldl (step name) known
    if next.length == known.length then known else close axs name next n

section
variable {δ : Type} {I : Interp δ} {σ : Ind → δ} {x : δ} {name : Ind → Bool}
  (named : ∀ a, name a = true → x = σ a)

include named in
/-- Invariant.
Says: one pass preserves truth of all known types at this element.
Does not say: one pass finds every applicable class assertion. -/
private theorem pass_sound (axs : List Axiom) (valid : ∀ ax ∈ axs, axiomHolds I σ ax)
    (known : List AtomicClass) (holds : ∀ c ∈ known, classHolds I c x) :
    ∀ c ∈ axs.foldl (step name) known, classHolds I c x := by
  induction axs generalizing known with
  | nil => exact holds
  | cons ax tail ih =>
    apply ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))
    have h := valid ax List.mem_cons_self
    cases ax <;> try exact holds
    · simp only [step]
      split
      · rename_i cond
        exact List.forall_mem_cons.mpr ⟨h x (holds _ cond.1), holds⟩
      · exact holds
    · simp only [step]
      split
      · rename_i cond
        exact List.forall_mem_cons.mpr ⟨by rw [named _ cond.1]; exact h, holds⟩
      · exact holds

    · simp only [step]
      split
      · rename_i cond
        exact List.forall_mem_cons.mpr ⟨(h x).mp (holds _ cond.1), holds⟩
      · split
        · rename_i cond
          exact List.forall_mem_cons.mpr ⟨(h x).mpr (holds _ cond.1), holds⟩
        · exact holds

include named in
/-- Invariant.
Says: the accumulated types are true for any number of rounds.
Does not say: the budget suffices to reach a fixed point. -/
private theorem close_sound (axs : List Axiom) (valid : ∀ ax ∈ axs, axiomHolds I σ ax)
    (known : List AtomicClass) (holds : ∀ c ∈ known, classHolds I c x) (fuel : Nat) :
    ∀ c ∈ close axs name known fuel, classHolds I c x := by
  induction fuel generalizing known with
  | zero => exact holds
  | succ n ih =>
    rw [close]
    split
    · exact holds
    · exact ih _ (pass_sound named axs valid known holds)

private def includesClass (known : List AtomicClass) (target : AtomicClass) : Bool :=
  known.contains .nothing || known.contains target

private theorem includesClass_sound {known : List AtomicClass} {target : AtomicClass}
    (holds : ∀ c ∈ known, classHolds I c x) (ok : includesClass known target = true) :
    classHolds I target x := by
  simp only [includesClass, Bool.or_eq_true, List.contains_iff_mem] at ok
  exact ok.elim (fun h => False.elim (holds _ h)) (holds _)

private def subsumed (axs : List Axiom) (fuel : Nat) (c d : AtomicClass) : Bool :=
  includesClass (close axs (fun _ => false) [.thing, c] fuel) d

private theorem subsumed_sound {axs : List Axiom} {fuel : Nat} {c d : AtomicClass}
    (valid : ∀ ax ∈ axs, axiomHolds I σ ax) (ok : subsumed axs fuel c d = true) :
    ∀ y, classHolds I c y → classHolds I d y := by
  intro y hy
  apply includesClass_sound _ ok
  apply close_sound (x := y) (name := fun _ => false) (by simp) axs valid [.thing, c]
  exact List.forall_mem_cons.mpr ⟨trivial, by simpa⟩

/-- Direct Semantics Table 4. An existing witness of p some C also
witnesses p some D if every C belongs to D. The role must agree. -/
private def someAt (axs : List Axiom) (fuel : Nat) (name : Ind → Bool)
    (known : List AtomicClass) (p : String) (d : AtomicClass) : Bool :=
  known.contains .nothing || axs.any fun ax =>
    match ax with
    | .subClassSome c q e => p == q && known.contains c && subsumed axs fuel e d
    | .assertSome a q e => p == q && name a && subsumed axs fuel e d
    | _ => false

include named in
private theorem someAt_sound {axs : List Axiom} {fuel : Nat} {known : List AtomicClass}
    {p : String} {d : AtomicClass} (valid : ∀ ax ∈ axs, axiomHolds I σ ax)
    (holds : ∀ c ∈ known, classHolds I c x) (ok : someAt axs fuel name known p d = true) :
    ∃ y, I.role p x y ∧ classHolds I d y := by
  rcases Bool.or_eq_true_iff.mp ok with bottom | witness
  · exact False.elim (holds _ (List.contains_iff_mem.mp bottom))
  obtain ⟨ax, mem, yes⟩ := List.any_eq_true.mp witness
  have h := valid ax mem
  cases ax <;> try contradiction
  case subClassSome c q e =>
    obtain ⟨⟨eq, hc⟩, he⟩ := Bool.and_eq_true_iff.mp yes |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨y, edge, filler⟩ := h x (holds c (List.contains_iff_mem.mp hc))
    rw [eq_of_beq eq]
    exact ⟨y, edge, subsumed_sound valid he y filler⟩
  case assertSome a q e =>
    obtain ⟨⟨eq, ha⟩, he⟩ := Bool.and_eq_true_iff.mp yes |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨y, edge, filler⟩ := h
    rw [eq_of_beq eq, named a ha]
    exact ⟨y, edge, subsumed_sound valid he y filler⟩

private def derive (ids : AtomicEquality.Index) (axs : List Axiom)
    (fuel : Nat) (goal : Axiom) : Bool :=
  axs.contains goal || match goal with
    | .equivalent c d => subsumed axs fuel c d && subsumed axs fuel d c
    | .subClass c d => subsumed axs fuel c d
    | .classAssertion a d => includesClass (close axs (ids.same a) [.thing] fuel) d
    | .same a b => ids.same a b
    | .different a b => ids.different a b
    | .subClassSome c p d =>
      someAt axs fuel (fun _ => false) (close axs (fun _ => false) [.thing, c] fuel) p d
    | .assertSome a p d =>
      someAt axs fuel (ids.same a) (close axs (ids.same a) [.thing] fuel) p d
    | _ => false

/-- A successful derivation holds in every model of its premise.
An inconclusive derivation supplies no negative evidence. -/
private theorem derive_sound {g : Graph} (model : AtomicGraph.Model I σ (.ofList g))
    (axs : List Axiom) (valid : ∀ ax ∈ axs, axiomHolds I σ ax)
    (fuel : Nat) (goal : Axiom)
    (ok : derive (AtomicEquality.index g) axs fuel goal = true) : axiomHolds I σ goal := by
  simp only [derive, Bool.or_eq_true, List.contains_iff_mem] at ok
  rcases ok with found | rule
  · exact valid _ found
  have alias (a b : Ind) (h : (AtomicEquality.index g).same a b = true) : σ a = σ b :=
    AtomicEquality.same_sound h _ I σ model
  cases goal with
  | noEffect | transitive => contradiction
  | equivalent =>
    obtain ⟨forward, backward⟩ := Bool.and_eq_true_iff.mp rule
    exact equivalent_iff.mpr ⟨subsumed_sound valid forward, subsumed_sound valid backward⟩
  | subClass => exact subsumed_sound valid rule
  | classAssertion a d =>
    exact includesClass_sound (close_sound (alias a) axs valid [.thing]
      (by simp [classHolds]) fuel) rule
  | same a b => exact alias a b rule
  | different => exact AtomicEquality.different_sound rule _ I σ model
  | subClassSome c p d =>
    intro y hy
    have holds : ∀ k ∈ [.thing, c], classHolds I k y :=
      List.forall_mem_cons.mpr ⟨trivial, by simpa⟩
    have anonymous : ∀ a : Ind, (fun _ => false) a = true → y = σ a := by simp
    exact someAt_sound anonymous valid (close_sound anonymous axs valid _ holds fuel) rule
  | assertSome a p d =>
    exact someAt_sound (alias a) valid (close_sound (alias a) axs valid [.thing]
      (by simp [classHolds]) fuel) rule

end

/-- Use the candidates lemma's restriction index only. No truth in this
auxiliary structure is used as evidence of entailment. -/
private def goalIndex (g : Graph) : FinModel :=
  { labels := #[], edges := #[], names := {}, sub := {}, topSub := [], restr := restrIndex g }

def check (premise conclusion : Graph) (fuel : Nat) : Bool :=
  match readAxioms premise with
  | none => false
  | some clauses =>
    let prove := derive (AtomicEquality.index premise) (clauses.map Subtype.val) fuel
    let index := goalIndex conclusion
    conclusion.all fun t =>
      restrIndexOk index t && (candidates index t).all prove && (roleCandidates t).all prove

/-- Conformance to the AtomicDirect reading of Direct Semantics §2.5.
Says: for a successful check, every source model also satisfies the goal.
Does not say: the supplied graphs are admitted. `assess` checks that separately. -/
theorem check_sound {premise conclusion : Graph} {fuel : Nat}
    (ok : check premise conclusion fuel = true) : Entails premise conclusion := by
  intro δ I σ model
  unfold check at ok
  split at ok
  · contradiction
  rename_i clauses _
  have valid : ∀ ax ∈ clauses.map Subtype.val, axiomHolds I σ ax := by
    intro ax member
    obtain ⟨mapped, _, rfl⟩ := List.mem_map.mp member
    obtain ⟨triple, ht, relation⟩ := mapped.property
    exact model triple ht mapped.val relation
  simp only [List.all_eq_true, Bool.and_eq_true] at ok
  have logical := (AtomicGraph.model_iff I σ premise).mp model
  intro triple member clause mapped
  rcases candidates_complete (M := goalIndex conclusion) (fun t m => (ok t m).1.1) mapped with
    rfl | candidate | role
  · trivial
  · exact derive_sound logical _ valid fuel clause ((ok triple member).1.2 clause candidate)
  · exact derive_sound logical _ valid fuel clause ((ok triple member).2 clause role)

#print axioms check_sound

/-- Both graphs have to be admitted even if the premise is inconsistent.
A failed positive or negative search supplies no evidence of its converse. -/
inductive Verdict (premise conclusion : Graph) where
  | closure (p : Accepted premise) (c : Accepted conclusion) (valid : Entails premise conclusion)
  | contradiction (p : Accepted premise) (c : Accepted conclusion) (noModel : ¬ Satisfiable premise)
  | counterexample (p : Accepted premise) (c : Accepted conclusion) (invalid : ¬ Entails premise conclusion)
  | unknown (reason : CertifiedDecision.UnknownReason)

def assess (premise conclusion : Graph) (fuel : Nat) : Verdict premise conclusion :=
  match hp : readOntology premise, hc : readOntology conclusion with
  | some ontology, some goal =>
    let p : Accepted premise := ⟨ontology, hp⟩
    let c : Accepted conclusion := ⟨goal, hc⟩
    let prove := fun reason =>
      if checked : check premise conclusion fuel = true then
        Verdict.closure p c (check_sound checked)
      else .unknown reason
    match search premise ontology fuel with
    | .model M =>
      if checked : checkCountermodel premise conclusion M = true then
        .counterexample p c (checkCountermodel_sound checked)
      else if failed : AtomicEquality.refutes premise conclusion = true then
        if checked : checkModel premise M = true then
          .counterexample p c (AtomicEquality.refutes_sound (checkModel_satisfiable checked) failed)
        else prove .certificateRejected
      else prove .certificateRejected
    | .clash cert =>
      match refuteChecked premise ontology hp fuel cert with
      | .inconsistent _ noModel => .contradiction p c noModel
      | .unknown reason => prove reason
      | .consistent _ _ => prove .certificateRejected
    | .budget => prove .budgetExhausted
    | .failed => prove .certificateRejected
  | _, _ => .unknown .unsupported

end L4Factoidal.OWL.AtomicEntailment
