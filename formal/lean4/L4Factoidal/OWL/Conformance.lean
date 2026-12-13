/-
OWL 2 Conformance, 11 December 2012, §§2.1, 2.2.1, 3.1, 3.2.4–6.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Document membership, checker class, semantics and test outcome are
different questions. This module has no dependency on the probe, graph
readers, rule engine, tableau or certificate checker.
-/
namespace L4Factoidal.OWL.Conformance

inductive Edition where
  | owl2004 | owl2009 | owl2012
  deriving Repr, DecidableEq

def Edition.year : Edition → String
  | .owl2004 => "2004" | .owl2009 => "2009" | .owl2012 => "2012"

inductive Language where
  | lite | dl | full | el | ql | rl
  deriving Repr, DecidableEq

def Language.name : Language → String
  | .lite => "Lite" | .dl => "DL" | .full => "Full"
  | .el => "EL" | .ql => "QL" | .rl => "RL"

def Edition.languages : Edition → List Language
  | .owl2004 => [.lite, .dl, .full]
  | .owl2009 | .owl2012 => [.dl, .full, .el, .ql, .rl]

inductive Semantics where
  | direct | rdfBased
  deriving Repr, DecidableEq

def Semantics.tag : Semantics → String
  | .direct => "DIRECT" | .rdfBased => "RDF-BASED"

/-- §2.1. DL includes ontology parsing and the global restrictions.
Each profile makes additional syntactic demands. A document may
belong to more than one profile. -/
structure OWL2Document where
  full : Prop
  dlRestrictions : Prop
  elRestrictions : Prop
  qlRestrictions : Prop
  rlRestrictions : Prop

def OWL2Document.inLanguage (d : OWL2Document) : Language → Prop
  | .lite => False
  | .full => d.full
  | .dl => d.full ∧ d.dlRestrictions
  | .el => d.full ∧ d.dlRestrictions ∧ d.elRestrictions
  | .ql => d.full ∧ d.dlRestrictions ∧ d.qlRestrictions
  | .rl => d.full ∧ d.dlRestrictions ∧ d.rlRestrictions

theorem profile_implies_dl {d : OWL2Document} {l : Language}
    (profile : l ∈ [Language.el, .ql, .rl]) (h : d.inLanguage l) :
    d.inLanguage .dl := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at profile
  rcases profile with rfl | rfl | rfl <;> exact ⟨h.1, h.2.1⟩

/-- §2.2.1. In particular the QL checker takes QL inputs and the
RL checker takes Full inputs. The profile of a test does not fix the
semantics. Direct interpretations require an ontology structure. -/
inductive Checker where
  | full | dl | el | ql | rl
  deriving Repr, DecidableEq

def Checker.input : Checker → Language
  | .full | .rl => .full
  | .dl => .dl
  | .ql => .ql
  | .el => .el

def Checker.accepts (c : Checker) (s : Semantics) (d : OWL2Document) : Prop :=
  d.inLanguage c.input ∧ (s = .direct → d.inLanguage .dl)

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

inductive Task where
  | positive | negative | consistency | inconsistency
  deriving Repr, DecidableEq

def tasks : List Task := [.positive, .negative, .consistency, .inconsistency]

def Task.tag : Task → String
  | .positive => "PositiveEntailmentTest"
  | .negative => "NegativeEntailmentTest"
  | .consistency => "ConsistencyTest"
  | .inconsistency => "InconsistencyTest"

def Task.isEntailment : Task → Bool
  | .positive | .negative => true
  | .consistency | .inconsistency => false

/-- The two APIs return *entailed* and *consistent*, respectively. -/
def Task.expected : Task → Bool
  | .positive | .consistency => true
  | .negative | .inconsistency => false

/-- §§2.2.1 and 3.1. Unknown is distinct from both polarities and from
an error. A strict compatibility target requires the expected answer
even where the Recommendation permits Unknown. -/
inductive Answer where
  | definite (value : Bool) | unknown | error
  deriving Repr, DecidableEq

/-- §2.2.1 separates mandatory error conditions from a search which
finishes normally but cannot determine the answer. -/
inductive Failure where
  | parsing | unsupportedDatatype | lexicalLimit | computation
  deriving DecidableEq, Repr

/-- Mandatory constraints on one answer. The caller supplies the actual
semantic proposition and any failure of the checking process. This makes
no decidability assumption about entailment. -/
def Answer.permitted (holds : Prop) (failure : Option Failure) (a : Answer) : Prop :=
  match failure, a with
  | some _, _ => a = .error
  | none, .definite true => holds
  | none, .definite false => ¬ holds
  | none, .unknown => True
  | none, .error => False

/-- The SHOULD concerning Unknown is conditional for the RL checker
under RDF-Based Semantics. Its condition is derivability by the RL/RDF
rules, not just membership of the input in the RL profile. -/
def Checker.shouldDecide (c : Checker) (s : Semantics) (rlDerivable : Prop) : Prop :=
  match c, s with
  | .rl, .rdfBased => rlDerivable
  | _, _ => True

theorem error_required (h : Prop) (f : Failure) (a : Answer) :
    a.permitted h (some f) ↔ a = .error := by cases a <;> rfl

theorem sound_definite (h : Prop) (b : Bool) :
    (Answer.definite b).permitted h none ↔ (b = true ↔ h) := by
  cases b <;> simp [Answer.permitted]

/-- Completeness is quantified over all applicable valid inputs given
sufficient resources. Finite test success alone cannot witness it. -/
def CompleteOn {α : Type} (valid : α → Prop) (run : α → Answer) : Prop :=
  ∀ x, valid x → ∃ b, run x = .definite b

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

#print axioms complete_sound
#print axioms error_required
#print axioms profile_implies_dl
#print axioms explicit_negative
#print axioms correct_iff
#print axioms wrong_iff
#print axioms score_total
#print axioms perfect_iff

end L4Factoidal.OWL.Conformance
