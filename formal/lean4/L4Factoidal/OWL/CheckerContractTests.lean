/-
Controls for both editions of OWL 2 Conformance §§2.1–2.2.1.
https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/#Entailment_Checker
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Entailment_Checker

The example behaviours are relations on maximal runs. They exercise
the logical implications without fixing a parser or a model theory.
-/
import L4Factoidal.OWL.CheckerContract

namespace L4Factoidal.OWL.Conformance.CheckerContract.Tests

variable {Doc : Type} (t : Theory Doc) (c : Regime) {q : Doc × Doc}

/-- The RL checker takes Full input. A failure of DL syntax on the
second document alone suffices to exclude a Direct question. -/
theorem direct_gap (r : OWL2Reference) (left : (t.facts r q.1).full)
    (right : (t.facts r q.2).full) (outside : ¬ (t.facts r q.2).inLanguage .dl) :
    t.Syntactic ⟨r,.rl,.direct⟩ q ∧ ¬ t.Domain ⟨r,.rl,.direct⟩ q ∧
      t.Domain ⟨r,.rl,.rdfBased⟩ q :=
  ⟨⟨left,right⟩,fun h => outside (h.2.2 rfl),
    (t.rdf_domain _ _ rfl).mpr ⟨left,right⟩⟩

/-- The single budget in these examples is deemed sufficient. -/
def adequate (_ : Doc × Doc) (_ : Unit) : Prop := True

def uniform (failure : Option Failure) (answer : Option Answer) : Behaviour Doc Unit where
  possible e := e.failure = failure ∧ e.answer = answer
  covers q r :=
    ⟨⟨q,r,failure,answer.map (fun a => (1,a))⟩,⟨rfl,by cases answer <;> rfl⟩,rfl,rfl⟩

theorem unknown_gap (valid : t.Syntactic c q) :
    Must t c (uniform none (some .unknown)) ∧
    Terminating t c (uniform none (some .unknown)) adequate ∧
    ¬ Complete t c (uniform none (some .unknown)) adequate := by
  refine ⟨?_,fun _ h => ⟨_,h.1.2,by nofun⟩,?_⟩
  · intro e run
    refine ⟨fun bad => (bad run.1).elim,?_⟩
    intro h a returned
    have eq := Option.some.inj (returned.symm.trans run.2)
    subst a
    exact (unknown_iff ..).mpr run.1
  · intro complete
    let e : Run Doc Unit := ⟨q,(),none,some (1,.unknown)⟩
    exact (complete_iff.mp complete).2 e ⟨⟨rfl,rfl⟩,valid,trivial⟩ rfl

/-- Where the question is defined, an Unknown meets the recommendation
only in the RL/RDF case with no first-order rule consequence. -/
theorem unknown_should_iff :
    Should t c (uniform none (some .unknown)) ↔
      ∀ q, ∀ h : t.Domain c q, c.checker = .rl ∧ c.semantics = .rdfBased ∧
        ¬ t.Derivable c q h := by
  constructor
  · intro ok q h
    let e : Run Doc Unit := ⟨q,(),none,some (1,.unknown)⟩
    exact (unknown_meetsShould_iff ..).mp (ok e ⟨rfl,rfl⟩ h _ rfl)
  · intro allowed e run h a returned
    have eq := Option.some.inj (returned.symm.trans run.2)
    subst a
    exact (unknown_meetsShould_iff ..).mpr (allowed _ h)

/-- Each of the four failure conditions forces Error, including
parsing failures outside the semantic domain. A finite Error still
fails the termination criterion on a valid input with sufficient resources. -/
theorem failure_gap (valid : t.Syntactic c q) (f : Failure) :
    Must t c (uniform (some f) (some .error)) ∧
    Should t c (uniform (some f) (some .error)) ∧
    ¬ Terminating t c (uniform (some f) (some .error)) adequate := by
  have sound : Must t c (uniform (some f) (some .error)) := by
    intro e run
    refine ⟨fun _ => run.2,?_⟩
    intro h a returned
    rw [run.1,must_error_iff]
    exact Option.some.inj (returned.symm.trans run.2)
  refine ⟨sound,?_,?_⟩
  · intro e run h a returned _ unknown
    have bad := Option.some.inj (returned.symm.trans run.2)
    rw [unknown] at bad
    contradiction
  · intro term
    let e : Run Doc Unit := ⟨q,(),some f,some (1,.error)⟩
    have bad := term.no_failure sound (e := e) ⟨⟨rfl,rfl⟩,valid,trivial⟩
    cases bad

/-- A divergence with no recorded failure yields no wrong answers.
Neither partial correctness nor the Unknown recommendation implies
that a checker returns. -/
theorem divergence_gap (valid : t.Syntactic c q) :
    Must t c (uniform none none) ∧ Should t c (uniform none none) ∧
    ¬ Terminating t c (uniform none none) adequate := by
  have absent (e : Run Doc Unit) (run : (uniform none none).possible e) (a : Answer) :
      e.answer ≠ some a := by rw [run.2]; nofun
  refine ⟨fun e run => ⟨fun bad => (bad run.1).elim,
    fun _ a h => (absent e run a h).elim⟩,fun e run _ a h => (absent e run a h).elim,?_⟩
  intro term
  let e : Run Doc Unit := ⟨q,(),none,none⟩
  obtain ⟨a,h,_⟩ := term e ⟨⟨rfl,rfl⟩,valid,trivial⟩
  cases h

/-- With no adequate budgets even a divergent behaviour satisfies
the conditional completeness guarantee. Availability detects the gap. -/
theorem budget_gap (valid : t.Syntactic c q) :
    Complete t c (uniform none none) (fun _ _ => False) ∧
    ¬ Available t c (fun _ (_ : Unit) => False) :=
  ⟨fun _ run => run.2.2.elim,fun avail => (avail q valid).elim (fun _ h => h)⟩

/-- Returning a Boolean on every run does not establish its truth. -/
theorem wrong_polarity (h : t.Domain c q) (yes : t.Holds c q h) :
    Complete t c (uniform none (some (.definite false))) adequate ∧
    ¬ Must t c (uniform none (some (.definite false))) := by
  refine ⟨fun _ run => ⟨false,run.1.2⟩,?_⟩
  intro ok
  let e : Run Doc Unit := ⟨q,(),none,some (1,.definite false)⟩
  exact ((ok e ⟨rfl,rfl⟩).2 h (.definite false) rfl).2.2 rfl yes

def choice (a b : Behaviour Doc Unit) : Behaviour Doc Unit where
  possible e := a.possible e ∨ b.possible e
  covers q r := by
    obtain ⟨e,run,h,k⟩ := a.covers q r
    exact ⟨e,.inl run,h,k⟩

/-- One successful branch for every input does not suffice when a
different execution on the same budget can return Unknown. -/
theorem extra_branch (valid : t.Syntactic c q) {b : Behaviour Doc Unit}
    (sound : Must t c b) (complete : Complete t c b adequate) :
    let mixed := choice b (uniform none (some .unknown))
    Must t c mixed ∧ Terminating t c mixed adequate ∧ ¬ Complete t c mixed adequate := by
  obtain ⟨ok,term,miss⟩ := unknown_gap t c valid
  refine ⟨?_,?_,?_⟩
  · intro e run
    exact run.elim (sound e) (ok e)
  · rintro e ⟨run,h⟩
    exact run.elim (fun left => complete.terminating e ⟨left,h⟩) (fun right => term e ⟨right,h⟩)
  · exact fun all => miss fun e run => all e ⟨.inr run.1,run.2⟩

#print axioms direct_gap
#print axioms unknown_gap
#print axioms unknown_should_iff
#print axioms failure_gap
#print axioms divergence_gap
#print axioms budget_gap
#print axioms wrong_polarity
#print axioms extra_branch
end L4Factoidal.OWL.Conformance.CheckerContract.Tests
