/-
Edition and test metadata, exhaustive error reporting and strict
project scores. OWL 2 obligations are independent of scorekeeping.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/
-/
import L4Factoidal.OWL.ConformanceSpec

namespace L4Factoidal.OWL.Conformance

def Edition.year : Edition → String
  | .owl2004 => "2004" | .owl2009 => "2009" | .owl2012 => "2012"

def Language.name : Language → String
  | .lite => "Lite" | .dl => "DL" | .full => "Full"
  | .el => "EL" | .ql => "QL" | .rl => "RL"

def Edition.languages : Edition → List Language
  | .owl2004 => [.lite, .dl, .full]
  | .owl2009 | .owl2012 => [.dl, .full, .el, .ql, .rl]

/-- The report enumerates precisely the names recognised in each edition.
Engine coverage is an independent field of the report. -/
theorem Edition.mem_languages_iff (e : Edition) (l : Language) :
    l ∈ e.languages ↔ e.hasLanguage l := by
  cases e <;> simp [Edition.languages, Edition.hasLanguage]

def Semantics.tag : Semantics → String
  | .direct => "DIRECT" | .rdfBased => "RDF-BASED"

/-- §3.2.4–6. Both positive and negative assertions carry information.
Absent and contradictory labels have no Boolean expectation. -/
inductive Annotation where
  | positive | negative | missing | conflict
  deriving Repr, DecidableEq

def annotation : Bool → Bool → Annotation
  | true, false => .positive
  | false, true => .negative
  | false, false => .missing
  | true, true => .conflict

def Annotation.expected? : Annotation → Option Bool
  | .positive => some true
  | .negative => some false
  | .missing | .conflict => none

theorem explicit_negative (p n : Bool) :
    (annotation p n).expected? = some false ↔ p = false ∧ n = true := by
  cases p <;> cases n <;> decide

def tasks : List Task := [.positive, .negative, .consistency, .inconsistency]

def Task.tag : Task → String
  | .positive => "PositiveEntailmentTest"
  | .negative => "NegativeEntailmentTest"
  | .consistency => "ConsistencyTest"
  | .inconsistency => "InconsistencyTest"

/-- Our failure log must account for every Error. §2.2.1 alone
requires Error for the listed failures without stating the converse. -/
def Answer.permitted (holds : Prop) (failure : Option Failure) (a : Answer) : Prop :=
  a.meetsMust holds failure ∧ (a = .error → failure ≠ none)

theorem error_required (h : Prop) (f : Failure) (a : Answer) :
    a.permitted h (some f) ↔ a = .error := by simp [Answer.permitted, must_error_iff]

theorem sound_definite (h : Prop) (b : Bool) :
    (Answer.definite b).permitted h none ↔ (b = true ↔ h) := by
  cases b <;> simp [Answer.permitted, Answer.meetsMust]

theorem complete_sound {α : Type} {valid holds : α → Prop} {run : α → Answer}
    (hc : CompleteOn valid run)
    (hs : ∀ x, valid x → (run x).permitted (holds x) none)
    {x : α} (hx : valid x) : run x = .definite true ↔ holds x := by
  obtain ⟨b, hb⟩ := hc x hx
  have h := hs x hx
  rw [hb, sound_definite] at h
  simp [hb, h]

inductive Result where
  | correct | wrong | unknown | error
  deriving Repr, DecidableEq

def assess (t : Task) : Answer → Result
  | .definite b => if b = t.expected then .correct else .wrong
  | .unknown => .unknown
  | .error => .error

theorem correct_iff (t : Task) (a : Answer) :
    assess t a = .correct ↔ a = .definite t.expected := by
  cases a <;> simp [assess]

theorem wrong_iff (t : Task) (a : Answer) :
    assess t a = .wrong ↔ a = .definite (!t.expected) := by
  cases a with
  | definite b => cases b <;> cases t <;> decide
  | _ => simp [assess]

theorem assess_obligations (t : Task) (a : Answer) :
    (assess t a ≠ .wrong ↔ t.meetsMust a) ∧
    (assess t a = .correct ↔ t.meetsShould a) :=
  ⟨not_congr (wrong_iff t a), correct_iff t a⟩

/-- Our compatibility target requires every test to meet the SHOULD. -/
structure Score where
  correct : Nat := 0
  wrong : Nat := 0
  unknown : Nat := 0
  error : Nat := 0
  deriving Repr, DecidableEq

def Score.total (s : Score) := s.correct + s.wrong + s.unknown + s.error

def Score.bump (s : Score) : Result → Score
  | .correct => {s with correct := s.correct + 1}
  | .wrong => {s with wrong := s.wrong + 1}
  | .unknown => {s with unknown := s.unknown + 1}
  | .error => {s with error := s.error + 1}

def Score.perfect (s : Score) : Bool := s.total != 0 && s.correct == s.total

theorem bump_total (s : Score) (r : Result) : (s.bump r).total = s.total + 1 := by
  cases r <;> simp only [Score.total, Score.bump] <;> omega

theorem score_total (xs : List Result) (s : Score) :
    (xs.foldl Score.bump s).total = s.total + xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, ih, bump_total, List.length_cons]; omega

theorem perfect_iff (s : Score) : s.perfect = true ↔
    s.correct > 0 ∧ s.wrong = 0 ∧ s.unknown = 0 ∧ s.error = 0 := by
  simp only [Score.perfect, Score.total, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  omega

#guard Checker.ql.input == .ql
#guard Checker.rl.input == .full
#guard !(Edition.owl2004.languages.contains .rl)
#guard !(Edition.owl2012.languages.contains .lite)
#guard !({} : Score).perfect
#guard !({correct := 349, unknown := 1} : Score).perfect
#guard assess .inconsistency (.definite false) == .correct
#guard assess .negative .unknown == .unknown

#print axioms Edition.mem_languages_iff
#print axioms assess_obligations
#print axioms complete_sound
#print axioms error_required
#print axioms explicit_negative
#print axioms correct_iff
#print axioms wrong_iff
#print axioms score_total
#print axioms perfect_iff

end L4Factoidal.OWL.Conformance
