/-
OWL 2 Conformance, 11 December 2012, §§2.1, 2.2.1 and 3.1.2.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

The caller supplies the syntactic and semantic facts. In particular,
no algorithm for deciding entailment or profile membership is assumed.
-/
namespace L4Factoidal.OWL.Conformance

/-- Recommendation dates. Only the 2012 checker clauses are formalised below. -/
inductive Edition where
  | owl2004 | owl2009 | owl2012
  deriving Repr, DecidableEq

inductive Language where
  | lite | dl | full | el | ql | rl
  deriving Repr, DecidableEq

/-- Language and profile names recognised by the respective Recommendations.
See OWL Overview §1.3 (2004) and OWL 2 Conformance §2.1 (both editions).
https://www.w3.org/TR/2004/REC-owl-features-20040210/
https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/
This relation says nothing about availability in a tool. -/
def Edition.hasLanguage : Edition → Language → Prop
  | .owl2004, l => l = .lite ∨ l = .dl ∨ l = .full
  | .owl2009, l | .owl2012, l => l = .dl ∨ l = .full ∨ l = .el ∨ l = .ql ∨ l = .rl

inductive Semantics where
  | direct | rdfBased
  deriving Repr, DecidableEq

/-- §2.1, RDF/XML documents. Full means valid RDF/XML.
DL includes ontology parsing and the global restrictions.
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

theorem OWL2Document.language_2012 {d : OWL2Document} {l : Language}
    (h : d.inLanguage l) : Edition.owl2012.hasLanguage l := by
  cases l <;> simp_all [OWL2Document.inLanguage, Edition.hasLanguage]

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

/-- Domain of the semantic question, after successful parsing. -/
def Checker.accepts (c : Checker) (s : Semantics) (d : OWL2Document) : Prop :=
  d.inLanguage c.input ∧ (s = .direct → d.inLanguage .dl)

/-- §§2.1–2.2.1. The checker must accept the RDF/XML serialisation in
its input class. The semantics and any limits on datatype lexical
forms must be discoverable, including via documentation. -/
def Checker.interfaceObligations {Document Limit : Type} (c : Checker) (s : Semantics)
    (facts : Document → OWL2Document) (acceptsRdfXml : Document → Prop)
    (reportsSemantics : Semantics → Prop) (hasLimit reportsLimit : Limit → Prop) : Prop :=
  (∀ d, (facts d).inLanguage c.input → acceptsRdfXml d) ∧
  reportsSemantics s ∧ (∀ l, hasLimit l → reportsLimit l)

inductive Task where
  | positive | negative | consistency | inconsistency
  deriving Repr, DecidableEq

def Task.isEntailment : Task → Bool
  | .positive | .negative => true
  | .consistency | .inconsistency => false

/-- The two APIs return *entailed* and *consistent*, respectively. -/
def Task.expected : Task → Bool
  | .positive | .consistency => true
  | .negative | .inconsistency => false

/-- §3.1.2.1–4. Conditions on the original test case. Both documents
in a catalogued entailment or non-entailment test are consistent.
A consistency or inconsistency test uses only the premise document. -/
def Task.valid (premiseConsistent conclusionConsistent entails : Prop) : Task → Prop
  | .positive => premiseConsistent ∧ conclusionConsistent ∧ entails
  | .negative => premiseConsistent ∧ conclusionConsistent ∧ ¬ entails
  | .consistency => premiseConsistent
  | .inconsistency => ¬ premiseConsistent

/-- §3.1.2.3–4 allows a consistency check to use entailment of an
inconsistent ontology. This selects the response polarity only.
Apply `Task.valid` to the original test. The inconsistent target
precludes treating the reduction as a new catalogued test case. -/
def Task.asEntailment : Task → Task
  | .consistency => .negative
  | .inconsistency => .positive
  | t => t

theorem asEntailment_expected (t : Task) :
    t.asEntailment.expected = (if t.isEntailment then t.expected else !t.expected) := by
  cases t <;> rfl

/-- §2.2.1 distinguishes an inconclusive search from an error. -/
inductive Answer where
  | definite (value : Bool) | unknown | error
  deriving Repr, DecidableEq

/-- §2.2.1 separates mandatory error conditions from a search which
finishes normally but cannot determine the answer. -/
inductive Failure where
  | parsing | unsupportedDatatype | lexicalLimit | computation
  deriving DecidableEq, Repr

/-- §2.2.1 MUST clauses for a single response. A recorded failure
requires Error. The listed failure cases are sufficient conditions.
A Boolean answer must agree with the selected model theory. -/
def Answer.meetsMust (holds : Prop) (failure : Option Failure) (a : Answer) : Prop :=
  (failure ≠ none → a = .error) ∧
  (a = .definite true → holds) ∧ (a = .definite false → ¬ holds)

theorem must_error_iff (h : Prop) (f : Failure) (a : Answer) :
    a.meetsMust h (some f) ↔ a = .error := by
  cases a <;> simp [Answer.meetsMust]

/-- Exhausting resources is a computation failure. Unknown is possible
only in the absence of all the named failures. -/
theorem unknown_iff (h : Prop) (f : Option Failure) :
    Answer.unknown.meetsMust h f ↔ f = none := by
  cases f <;> simp [Answer.meetsMust]

/-- The SHOULD concerning Unknown is conditional for the RL checker
under RDF-Based Semantics. It depends on derivability by the RL/RDF
rules independently of membership in the RL profile. -/
def Checker.shouldDecide (c : Checker) (s : Semantics) (rlDerivable : Prop) : Prop :=
  match c, s with
  | .rl, .rdfBased => rlDerivable
  | _, _ => True

/-- The §2.2.1 recommendation concerns Unknown only. For RL,
`rlDerivable` denotes first-order consequence with the RL/RDF rules. -/
def Checker.meetsShould (c : Checker) (s : Semantics) (rlDerivable : Prop) (a : Answer) : Prop :=
  c.shouldDecide s rlDerivable → a ≠ .unknown

theorem unknown_meetsShould_iff (c : Checker) (s : Semantics) (rlDerivable : Prop) :
    c.meetsShould s rlDerivable .unknown ↔ c = .rl ∧ s = .rdfBased ∧ ¬ rlDerivable := by
  cases c <;> cases s <;> simp [Checker.meetsShould, Checker.shouldDecide]

/-- §3.1.2 on an applicable test with access to imports. The MUST NOT
forbids the opposite result. The SHOULD recommends the expected one.
For responses to the optional reduction use `t.asEntailment`. -/
def Task.meetsMust (t : Task) (a : Answer) : Prop := a ≠ .definite (!t.expected)

def Task.meetsShould (t : Task) (a : Answer) : Prop := a = .definite t.expected

theorem Task.must_of_sound {t : Task} {p q entails : Prop} {a : Answer} {f : Option Failure}
    (valid : t.valid p q entails)
    (sound : a.meetsMust (if t.isEntailment then entails else p) f) :
    t.meetsMust a := by
  intro wrong
  subst a
  cases t with
  | positive => exact sound.2.2 rfl valid.2.2
  | negative => exact valid.2.2 (sound.2.1 rfl)
  | consistency => exact sound.2.2 rfl valid
  | inconsistency => exact valid (sound.2.1 rfl)

/-- §2.2.1. Given sufficient resources, on syntactically valid inputs
the checker must return within finite time to be terminating. Here
`none` means divergence. A returned Error also fails this criterion. -/
def TerminatingOn {α : Type} (valid : α → Prop) (run : α → Option Answer) : Prop :=
  ∀ x, valid x → ∃ a, run x = some a ∧ a ≠ .error

/-- Completeness is quantified over all applicable valid inputs given
sufficient resources. Finite test success alone cannot witness it. -/
def CompleteOn {α : Type} (valid : α → Prop) (run : α → Answer) : Prop :=
  ∀ x, valid x → ∃ b, run x = .definite b

theorem complete_terminates {α : Type} {valid : α → Prop} {run : α → Answer}
    (h : CompleteOn valid run) : TerminatingOn valid (fun x => some (run x)) := by
  intro x hx
  obtain ⟨b, hb⟩ := h x hx
  exact ⟨.definite b, congrArg some hb, by simp⟩

#print axioms profile_implies_dl
#print axioms asEntailment_expected
#print axioms must_error_iff
#print axioms unknown_iff
#print axioms unknown_meetsShould_iff
#print axioms Task.must_of_sound
#print axioms complete_terminates

end L4Factoidal.OWL.Conformance
