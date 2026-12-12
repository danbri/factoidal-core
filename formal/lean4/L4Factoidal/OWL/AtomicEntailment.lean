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
import L4Factoidal.OWL.AtomicModel

namespace L4Factoidal.OWL.AtomicEntailment

open L4Factoidal.RDF L4Factoidal.OWL.AtomicDirect L4Factoidal.OWL.AtomicModel

/-! ## Atomic subclass and instance closure -/

/-- Extend the known types of one element. For an individual, include its
class assertions. For a subclass goal the element is arbitrary. -/
private def step (name : Option String) (known : List AtomicClass) (ax : Axiom) :
    List AtomicClass :=
  match ax with
  | .subClass c d => if c ∈ known ∧ d ∉ known then d :: known else known
  | .classAssertion a d => if name = some a ∧ d ∉ known then d :: known else known
  | _ => known

private def close (axs : List Axiom) (name : Option String) (known : List AtomicClass) :
    Nat → List AtomicClass
  | 0 => known
  | n+1 =>
    let next := axs.foldl (step name) known
    if next.length == known.length then known else close axs name next n

section
variable {δ : Type} {I : Interp δ} {σ : Ind → δ} {x : δ} {name : Option String}
  (named : ∀ a, name = some a → x = σ a)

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

private def derive (axs : List Axiom) (fuel : Nat) (goal : Axiom) : Bool :=
  axs.contains goal || match goal with
    | .subClass c d => (close axs none [.thing, c] fuel).contains d
    | .classAssertion a d => (close axs (some a) [.thing] fuel).contains d
    | .same a b => a == b || axs.contains (.same b a)
    | .different a b => axs.contains (.different b a)
    | _ => false

/-- Conformance to the structural axiom interpretation.
Says: a successful single-goal derivation holds in every model of its axioms.
Does not say: a failed derivation has a countermodel. -/
private theorem derive_sound (axs : List Axiom) (valid : ∀ ax ∈ axs, axiomHolds I σ ax)
    (fuel : Nat) (goal : Axiom) (ok : derive axs fuel goal = true) : axiomHolds I σ goal := by
  simp only [derive, Bool.or_eq_true, List.contains_iff_mem] at ok
  rcases ok with found | rule
  · exact valid _ found
  cases goal <;> simp only [List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq] at rule
  · contradiction
  · rename_i c d
    intro y hy
    apply close_sound (x := y) (name := none) (by simp) axs valid [.thing, c] _ fuel d rule
    exact List.forall_mem_cons.mpr ⟨trivial, by simpa⟩
  · rename_i a d
    apply close_sound (x := σ a) (name := some a) (by simp) axs valid [.thing] _ fuel d rule
    simp [classHolds]
  · rcases rule with rfl | h
    · rfl
    · exact Eq.symm (valid _ h)
  · exact Ne.symm (valid _ rule)
  all_goals contradiction

end

/-- Use the candidates lemma's restriction index only. No truth in this
auxiliary structure is used as evidence of entailment. -/
private def goalIndex (g : Graph) : FinModel :=
  { labels := #[], edges := #[], names := {}, sub := {}, topSub := [], restr := restrIndex g }

def check (premise conclusion : Graph) (fuel : Nat) : Bool :=
  match readAxioms premise with
  | none => false
  | some clauses =>
    let prove := derive (clauses.map Subtype.val) fuel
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
  intro triple member clause mapped
  rcases candidates_complete (M := goalIndex conclusion) (fun t m => (ok t m).1.1) mapped with
    rfl | candidate | role
  · trivial
  · exact derive_sound _ valid fuel clause ((ok triple member).1.2 clause candidate)
  · exact derive_sound _ valid fuel clause ((ok triple member).2 clause role)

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
