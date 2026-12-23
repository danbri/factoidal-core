/-
OWL 2 Conformance (2012), §§2.1.1, 2.2.1 and 3.1.2, Appendix §4.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Relate a Direct checker to one concrete choice of canonical input
readings. Document and entailment agreement are separate hypotheses.
A checker on different closures or a different datatype map need not
agree. The optional consistency reduction requires an independently
admissible inconsistent target, outside the original task roles.
-/
import L4Factoidal.OWL.MappingTaskDomain
import L4Factoidal.OWL.CheckerContract
import L4Factoidal.OWL.DirectConsistencyReduction

namespace L4Factoidal.OWL.Mapping.FirstReading
open Conformance Conformance.CheckerContract Profiles.Identification

variable {Doc Resource V : Type} {I : Purpose → Type} {D : DS.DatatypeMap V}
    {r : FirstReading} {t : Task} {docs : ∀ role, RdfInput (I role)}
    {v : DS.Vocabulary D} {O : Purpose → DS.Ontology}
    {theory : Theory Doc} {files : Purpose → Doc} {c : Checker}

/-- A request has exactly the premise and the goal of the same task.
For positive and negative tasks the two goal roles differ. -/
def request (t : Task) (files : Purpose → Doc) (_ : t.isEntailment = true) : Doc × Doc :=
  (files .premise, files (t.goal.getD .premise))

private theorem pair_iff (question : t.isEntailment = true) (P : Purpose → Prop) :
    (∀ role, t.uses role → P role) ↔ P .premise ∧ P (t.goal.getD .premise) := by
  cases t <;> simp [Task.isEntailment, Task.uses, Task.goal] at question ⊢

/-- The syntax facts agree for each required role at the specified
reading. This does not identify the underlying retrievals, closures
or datatype maps. Semantic agreement is a separate hypothesis. -/
def Corresponds (theory : Theory Doc) (files : Purpose → Doc) (r : FirstReading)
    (docs : ∀ role, RdfInput (I role)) (D : DS.DatatypeMap V) (t : Task) : Prop :=
  ∀ role, t.uses role → theory.facts .second (files role) = r.document (docs role) D

theorem TaskBlocked.outside (bad : r.TaskBlocked t docs)
    (question : t.isEntailment = true) (same : Corresponds theory files r docs D t)
    (c : Checker) :
    ¬ theory.Domain ⟨.second,c,.direct⟩ (request t files question) := by
  intro accepted
  apply bad.no_direct D c
  intro role used
  rw [← same role used]
  exact (pair_iff question
    (fun role => c.accepts .direct (theory.facts .second (files role)))).mpr accepted role used

theorem TaskBlocked.syntactic (bad : r.TaskBlocked t docs)
    (question : t.isEntailment = true) (same : Corresponds theory files r docs D t)
    (c : Checker) (s : Semantics) :
    theory.Syntactic ⟨.second,c,s⟩ (request t files question) ↔
      (∀ role, t.uses role → (docs role).xml) ∧ (c = .full ∨ c = .rl) := by
  rw [← bad.syntax_iff D c]
  apply Iff.trans (pair_iff question
    (fun role => (theory.facts .second (files role)).inLanguage c.input)).symm
  exact forall_congr' fun role => forall_congr' fun used => by rw [same role used]

theorem DLTask.domain (valid : r.DLTask v t docs O) (question : t.isEntailment = true)
    (same : Corresponds theory files r docs D t) :
    theory.Domain ⟨.second,.dl,.direct⟩ (request t files question) := by
  apply (pair_iff question
    (fun role => Checker.dl.accepts .direct (theory.facts .second (files role)))).mp
  intro role used
  rw [same role used]
  have ok := (valid.1 role used).dl
  exact ⟨ok,fun _ => ok⟩

variable {b : Behaviour Doc Resource} {sufficient : Doc × Doc → Resource → Prop}

/-- A mandatory Error on a syntactically accepted Full or RL pair
cannot be counted as a terminating response. This implication requires
a real failed execution with adequate resources. The mapping obstruction
alone says nothing about which requests a tool has executed. -/
theorem TaskBlocked.failed_run (bad : r.TaskBlocked t docs)
    (question : t.isEntailment = true) (same : Corresponds theory files r docs D t)
    (xml : ∀ role, t.uses role → (docs role).xml) (kind : c = .full ∨ c = .rl)
    (sound : Must theory ⟨.second,c,.direct⟩ b) {e : Run Doc Resource} (run : b.possible e)
    (input : e.input = request t files question) (failed : e.failure = some .parsing)
    (enough : sufficient e.input e.resources) :
    (∃ n, e.result = some (n,.error)) ∧ ¬ Terminating theory ⟨.second,c,.direct⟩ b sufficient := by
  refine ⟨sound.error run failed,?_⟩
  intro term
  have accepted := (bad.syntactic question same c .direct).mpr ⟨xml,kind⟩
  have clean := term.no_failure sound (e := e) ⟨run,input.symm ▸ accepted,enough⟩
  rw [failed] at clean
  contradiction

/-- §3.1.2.1–2. On a valid test the opposite Boolean is forbidden
even for checkers without termination or completeness guarantees. -/
theorem DLTask.no_wrong_answer (valid : r.DLTask v t docs O) (question : t.isEntailment = true)
    (same : Corresponds theory files r docs D t)
    (meaning : theory.Holds _ _ (valid.domain question same) ↔
      DS.Entails v (O .premise) (O (t.goal.getD .premise)))
    (sound : Must theory ⟨.second,.dl,.direct⟩ b)
    {e : Run Doc Resource} (run : b.possible e) (input : e.input = request t files question)
    {a : Answer} (returned : e.answer = some a) : t.meetsMust a := by
  have ok := (sound e run).2
  rw [input] at ok
  have answer := ok (valid.domain question same) a returned
  apply Task.must_of_sound (f := e.failure) valid.2
  rw [if_pos question, ← meaning]
  exact answer

private theorem expected_of_must {e : Run Doc Resource}
    (complete : Complete theory ⟨.second,.dl,.direct⟩ b sufficient)
    (run : Eligible theory ⟨.second,.dl,.direct⟩ b sufficient e)
    (must : ∀ {a}, e.answer = some a → t.meetsMust a) :
    ∃ n, e.result = some (n,.definite t.expected) := by
  obtain ⟨value,returned⟩ := complete e run
  have ok := must returned
  unfold Task.meetsMust at ok
  have eq : value = t.expected := by
    generalize t.expected = w at ok ⊢
    cases value <;> cases w <;> first | rfl | exact (ok rfl).elim
  rw [← eq]
  exact (e.return_iff _).mp returned

/-- Under the correct test label, the semantic answer of every
adequate run of a sound and complete DL checker has the expected
polarity. Completeness concerns *all* eligible runs. -/
theorem DLTask.expected (valid : r.DLTask v t docs O) (question : t.isEntailment = true)
    (same : Corresponds theory files r docs D t)
    (meaning : theory.Holds _ _ (valid.domain question same) ↔
      DS.Entails v (O .premise) (O (t.goal.getD .premise)))
    (sound : Must theory ⟨.second,.dl,.direct⟩ b)
    (complete : Complete theory ⟨.second,.dl,.direct⟩ b sufficient)
    {e : Run Doc Resource} (run : Eligible theory ⟨.second,.dl,.direct⟩ b sufficient e)
    (input : e.input = request t files question) :
    ∃ n, e.result = some (n,.definite t.expected) := by
  exact expected_of_must complete run (valid.no_wrong_answer question same meaning sound run.1 input)

section Reduction
variable {target : Doc} {Q : DS.Ontology}

/-- An inconsistent target must separately be in the checker's input
language. It is not a positive or negative test's consistent goal. -/
theorem DLTask.reduction_domain (valid : r.DLTask v t docs O)
    (same : Corresponds theory files r docs D t)
    (admitted : (theory.facts .second target).inLanguage .dl) :
    theory.Domain ⟨.second,.dl,.direct⟩ (files .premise,target) := by
  have premise := (valid.1 .premise (.inl rfl)).dl
  rw [← same .premise (.inl rfl)] at premise
  exact ⟨⟨premise,fun _ => premise⟩,⟨admitted,fun _ => admitted⟩⟩

/-- §§3.1.2.3–4. Only the polarity of the reduced question is
constrained. A consistent premise requires non-entailment. -/
theorem DLTask.reduced_must (valid : r.DLTask v t docs O) (kind : t.isEntailment = false)
    (same : Corresponds theory files r docs D t)
    (admitted : (theory.facts .second target).inLanguage .dl)
    (inconsistent : ¬ DS.Satisfiable v Q)
    (meaning : theory.Holds _ _ (valid.reduction_domain same admitted) ↔ DS.Entails v (O .premise) Q)
    (sound : Must theory ⟨.second,.dl,.direct⟩ b)
    {e : Run Doc Resource} (run : b.possible e) (input : e.input = (files .premise,target))
    {a : Answer} (returned : e.answer = some a) : t.asEntailment.meetsMust a := by
  have ok := (sound e run).2
  rw [input] at ok
  have answer := ok (valid.reduction_domain same admitted) a returned
  rw [meaning, Task.reduced_response_iff v O kind valid.2 inconsistent] at answer
  exact answer.2

theorem DLTask.reduced_expected (valid : r.DLTask v t docs O) (kind : t.isEntailment = false)
    (same : Corresponds theory files r docs D t)
    (admitted : (theory.facts .second target).inLanguage .dl)
    (inconsistent : ¬ DS.Satisfiable v Q)
    (meaning : theory.Holds _ _ (valid.reduction_domain same admitted) ↔ DS.Entails v (O .premise) Q)
    (sound : Must theory ⟨.second,.dl,.direct⟩ b)
    (complete : Complete theory ⟨.second,.dl,.direct⟩ b sufficient)
    {e : Run Doc Resource} (run : Eligible theory ⟨.second,.dl,.direct⟩ b sufficient e)
    (input : e.input = (files .premise,target)) :
    ∃ n, e.result = some (n,.definite t.asEntailment.expected) :=
  expected_of_must complete run
    (valid.reduced_must kind same admitted inconsistent meaning sound run.1 input)

end Reduction

#print axioms TaskBlocked.outside
#print axioms TaskBlocked.syntactic
#print axioms TaskBlocked.failed_run
#print axioms DLTask.domain
#print axioms DLTask.no_wrong_answer
#print axioms DLTask.expected
#print axioms DLTask.reduction_domain
#print axioms DLTask.reduced_must
#print axioms DLTask.reduced_expected
end L4Factoidal.OWL.Mapping.FirstReading
