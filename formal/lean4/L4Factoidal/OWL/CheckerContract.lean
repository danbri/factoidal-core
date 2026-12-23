/-
OWL 2 Conformance §§2.1–2.2.1, 27 October 2009 and 11 December 2012.
https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/#Entailment_Checker
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Entailment_Checker

The same checker clauses apply in both editions. The reference selects
the syntax, meanings and entailment relation, including the historical
XSD reference of first edition §2.3. This contract concerns the required
RDF/XML input language. It describes maximal executions independently
of the algorithm, availability of resources and any test catalogue.
-/
import L4Factoidal.OWL.ToolConformance

namespace L4Factoidal.OWL.Conformance.CheckerContract

structure Regime where
  reference : OWL2Reference
  checker : Checker
  semantics : Semantics

/-- §§2.1–2.2. Ont(d) is the canonical ontology structure for Direct
Semantics or the RDF graph for RDF-Based Semantics. It is supplied
only where the requisite syntactic conditions hold. The last field
denotes FO(Ont(d1)) ∪ R ⊨ FO(Ont(d2)) for the RL/RDF rules. -/
structure Theory (Doc : Type) where
  facts : OWL2Reference → Doc → OWL2Document
  Ont : OWL2Reference → Semantics → Type
  denote : ∀ r s d, Checker.full.accepts s (facts r d) → Ont r s
  entails : ∀ r s, Ont r s → Ont r s → Prop
  rules : ∀ r, Ont r .rdfBased → Ont r .rdfBased → Prop

variable {Doc Resource Limit : Type}

namespace Theory
variable (t : Theory Doc) (c : Regime) (q : Doc × Doc)

/-- §2.1.1. Test both documents against the checker's input class.
The RL checker accepts Full syntax, including non-RL inputs. -/
def Syntactic : Prop :=
  (t.facts c.reference q.1).inLanguage c.checker.input ∧
  (t.facts c.reference q.2).inLanguage c.checker.input

/-- §2.2.1 additionally requires two DL ontology structures for the
Direct semantic question. An actual parsing failure is a run event. -/
def Domain : Prop :=
  c.checker.accepts c.semantics (t.facts c.reference q.1) ∧
  c.checker.accepts c.semantics (t.facts c.reference q.2)

theorem domain_iff : t.Domain c q ↔ t.Syntactic c q ∧
    (c.semantics = .direct →
      (t.facts c.reference q.1).inLanguage .dl ∧ (t.facts c.reference q.2).inLanguage .dl) :=
  ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,fun d => ⟨h.1.2 d,h.2.2 d⟩⟩,
   fun h => ⟨⟨h.1.1,fun d => (h.2 d).1⟩,⟨h.1.2,fun d => (h.2 d).2⟩⟩⟩

theorem rdf_domain (rdf : c.semantics = .rdfBased) : t.Domain c q ↔ t.Syntactic c q := by
  simp [domain_iff,rdf]

private theorem full {d : OWL2Document} {k : Language} (h : d.inLanguage k) : d.full := by
  cases k with
  | lite => contradiction
  | full => exact h
  | dl | el | ql | rl => exact h.1

/-- Semantic truth is defined on a pair in the domain. A failed
computation never changes the truth of this proposition. -/
def Holds (h : t.Domain c q) : Prop :=
  t.entails c.reference c.semantics
    (t.denote _ _ q.1 ⟨full h.1.1,h.1.2⟩)
    (t.denote _ _ q.2 ⟨full h.2.1,h.2.2⟩)

def Derivable (h : t.Domain c q) : Prop :=
  t.rules c.reference
    (t.denote _ _ q.1 ⟨full h.1.1,by nofun⟩)
    (t.denote _ _ q.2 ⟨full h.2.1,by nofun⟩)

end Theory

/-- One maximal run has either no return or a single answer after
a finite number of CPU cycles. The failure field records any applicable
§2.2.1 failure, including a lexical limit on either input. If several
apply, any one suffices since each forces the same answer. -/
structure Run (Doc Resource : Type) where
  input : Doc × Doc
  resources : Resource
  failure : Option Failure
  result : Option (Nat × Answer)

def Run.answer (e : Run Doc Resource) : Option Answer := e.result.map Prod.snd

theorem Run.return_iff (e : Run Doc Resource) (a : Answer) :
    e.answer = some a ↔ ∃ cycles, e.result = some (cycles,a) := by
  unfold answer
  cases e.result with
  | none => simp
  | some z => cases z; simp

/-- The relation allows different times and outcomes on repeated
calls. Even a divergent execution is represented, so an empty set of
runs cannot witness a universal guarantee for a given input and budget. -/
structure Behaviour (Doc Resource : Type) where
  possible : Run Doc Resource → Prop
  covers : ∀ q r, ∃ e, possible e ∧ e.input = q ∧ e.resources = r

variable (t : Theory Doc) (c : Regime) (b : Behaviour Doc Resource)
    (sufficient : Doc × Doc → Resource → Prop)

/-- §2.2.1 MUST. Named failures require an actual Error return,
including when Ont(d) is unavailable. For each defined question,
every returned Boolean must have the prescribed semantic polarity.
Outside the domain only the failure implication applies. No converse
from Error to a particular failure is assumed. -/
def Must : Prop :=
  ∀ e, b.possible e →
    (e.failure ≠ none → e.answer = some .error) ∧
    ∀ (h : t.Domain c e.input) a, e.answer = some a → a.meetsMust (t.Holds c e.input h) e.failure

/-- Combine the response obligations with the independent input
and disclosure duties. Publication is conditional on being a publisher
and is treated separately by Conformance.Publication. -/
def Obligations (acceptsRdfXml : Doc → Prop) (reportsSemantics : Semantics → Prop)
    (hasLimit reportsLimit : Limit → Prop) : Prop :=
  c.checker.interfaceObligations c.semantics (t.facts c.reference)
    acceptsRdfXml reportsSemantics hasLimit reportsLimit ∧ Must t c b

/-- §2.2.1 SHOULD NOT return Unknown. Only RL under RDF-Based
Semantics makes this recommendation conditional on rule consequence. -/
def Should : Prop :=
  ∀ e, b.possible e → ∀ (h : t.Domain c e.input) a, e.answer = some a →
    c.checker.meetsShould c.semantics (t.Derivable c e.input h) a

/-- Sufficient resources are a hypothesis about an input and a budget,
independent of which run occurs. We read “syntactically-valid inputs”
in §2.2.1 as validity for the declared input class in §2.1.1. For
Full and RL under Direct Semantics this is a stronger guarantee than
restricting to pairs with two DL structures. -/
def Eligible (e : Run Doc Resource) : Prop :=
  b.possible e ∧ t.Syntactic c e.input ∧ sufficient e.input e.resources

/-- Resource availability is separate from the two conditional
guarantees. It can justify a claim that an adequate run actually exists. -/
def Available : Prop := ∀ q, t.Syntactic c q → ∃ r, sufficient q r

/-- §2.2.1. Both guarantees range over all syntactically valid pairs,
including runs that fail. Neither definition filters by semantic truth. -/
def Terminating : Prop := TerminatingOn (Eligible t c b sufficient) Run.answer

def Complete : Prop :=
  ∀ e, Eligible t c b sufficient e → ∃ v, e.answer = some (.definite v)

variable {t c b sufficient} {e : Run Doc Resource}

theorem eligible_exists (available : Available t c sufficient) (b : Behaviour Doc Resource)
    {q} (valid : t.Syntactic c q) :
    ∃ e, Eligible t c b sufficient e ∧ e.input = q := by
  obtain ⟨r,enough⟩ := available q valid
  obtain ⟨e,run,input,res⟩ := b.covers q r
  exact ⟨e,⟨run,input.symm ▸ valid,by rwa [input,res]⟩,input⟩

theorem Complete.terminating (complete : Complete t c b sufficient) :
    Terminating t c b sufficient := by
  intro e he
  obtain ⟨v,h⟩ := complete e he
  exact ⟨_,h,by nofun⟩

/-- Recover the original answer-valued predicate when the proposed
answers are actually returned on all runs in scope. No default value
is substituted for a divergent run. -/
theorem completeOn_iff {response : Run Doc Resource → Answer}
    (finite : ∀ e, Eligible t c b sufficient e → e.answer = some (response e)) :
    Complete t c b sufficient ↔ CompleteOn (Eligible t c b sufficient) response := by
  constructor
  · intro complete e run
    obtain ⟨v,ans⟩ := complete e run
    exact ⟨v,Option.some.inj ((finite e run).symm.trans ans)⟩
  · intro total e run
    obtain ⟨v,ans⟩ := total e run
    exact ⟨v,(finite e run).trans (congrArg some ans)⟩

theorem Terminating.finite (term : Terminating t c b sufficient)
    (run : Eligible t c b sufficient e) :
    ∃ cycles a, e.result = some (cycles,a) ∧ a ≠ .error := by
  obtain ⟨a,returned,ok⟩ := term e run
  obtain ⟨n,hit⟩ := (e.return_iff a).mp returned
  exact ⟨n,a,hit,ok⟩

/-- All four named failures require a return even if the failed
parse left the semantic question undefined. -/
theorem Must.error (sound : Must t c b) (possible : b.possible e)
    {f : Failure} (failed : e.failure = some f) : ∃ n, e.result = some (n,.error) :=
  (e.return_iff .error).mp ((sound e possible).1 (by rw [failed]; nofun))

/-- A named failure even on one adequately resourced valid run
precludes termination as defined in §2.2.1. -/
theorem Terminating.no_failure (term : Terminating t c b sufficient)
    (sound : Must t c b) (run : Eligible t c b sufficient e) : e.failure = none := by
  obtain ⟨a,returned,ok⟩ := term e run
  apply Decidable.byContradiction
  intro bad
  exact ok (Option.some.inj (returned.symm.trans ((sound e run.1).1 bad)))

/-- On each eligible run the only gap between the two guarantees
is a possible Unknown. -/
theorem complete_iff :
    Complete t c b sufficient ↔ Terminating t c b sufficient ∧
      ∀ e, Eligible t c b sufficient e → e.answer ≠ some .unknown := by
  constructor
  · intro complete
    refine ⟨complete.terminating,?_⟩
    intro e run
    obtain ⟨_,h⟩ := complete e run
    rw [h]
    nofun
  · rintro ⟨term,no⟩ e run
    obtain ⟨a,returned,ok⟩ := term e run
    cases a with
    | error => exact (ok rfl).elim
    | unknown => exact (no e run returned).elim
    | definite v => exact ⟨v,returned⟩

/-- The recommendation closes the gap wherever it applies. -/
theorem Terminating.decides (term : Terminating t c b sufficient)
    (should : Should t c b) (run : Eligible t c b sufficient e)
    (h : t.Domain c e.input)
    (recommended : c.checker.shouldDecide c.semantics (t.Derivable c e.input h)) :
    ∃ v, e.answer = some (.definite v) := by
  obtain ⟨a,returned,ok⟩ := term e run
  have no := should e run.1 h a returned recommended
  cases a with
  | unknown => exact (no rfl).elim
  | error => exact (ok rfl).elim
  | definite v => exact ⟨v,returned⟩

/-- For RDF-Based Semantics outside the RL checker class the
recommendation applies to every syntactically valid input pair.
The implication uses compliance with SHOULD as an extra hypothesis. -/
theorem Terminating.complete_rdf (term : Terminating t c b sufficient)
    (should : Should t c b) (rdf : c.semantics = .rdfBased) (other : c.checker ≠ .rl) :
    Complete t c b sufficient := by
  intro e run
  have domain := (t.rdf_domain c e.input rdf).mpr run.2.1
  apply term.decides should run domain
  cases cls : c.checker <;> first | exact (other cls).elim | trivial

/-- Soundness excludes conflicting Boolean answers even when budgets
and choices differ, with no completeness or termination assumption. -/
theorem Must.agree (sound : Must t c b) {f : Run Doc Resource} {u v : Bool}
    (left : b.possible e) (right : b.possible f) (same : f.input = e.input)
    (h : t.Domain c e.input) (first : e.answer = some (.definite u))
    (second : f.answer = some (.definite v)) : u = v := by
  have l := (sound e left).2 h _ first
  have r := (sound f right).2
  rw [same] at r
  have k := r h _ second
  cases u <;> cases v
  · rfl
  · exact (l.2.2 rfl (k.2.1 rfl)).elim
  · exact (k.2.2 rfl (l.2.1 rfl)).elim
  · rfl

/-- Both polarities are exact for every adequate execution, including
all nondeterministic choices. The time bound may depend on the run. -/
theorem Complete.exact_answers (complete : Complete t c b sufficient)
    (sound : Must t c b) (run : Eligible t c b sufficient e) (h : t.Domain c e.input) :
    ((∃ n, e.result = some (n,.definite true)) ↔ t.Holds c e.input h) ∧
    ((∃ n, e.result = some (n,.definite false)) ↔ ¬ t.Holds c e.input h) := by
  rw [← Run.return_iff,← Run.return_iff]
  obtain ⟨v,ans⟩ := complete e run
  have ok := (sound e run.1).2 h _ ans
  cases v with
  | false => simp [ans,ok.2.2 rfl]
  | true => simp [ans,ok.2.1 rfl]

/-- With an adequate budget available, the exact response exists for
each defined semantic question. -/
theorem Complete.witness (complete : Complete t c b sufficient)
    (sound : Must t c b) (available : Available t c sufficient) {q : Doc × Doc}
    (h : t.Domain c q) :
    ∃ e, Eligible t c b sufficient e ∧ e.input = q ∧
      ((∃ n, e.result = some (n,.definite true)) ↔ t.Holds c q h) ∧
      ((∃ n, e.result = some (n,.definite false)) ↔ ¬ t.Holds c q h) := by
  obtain ⟨e,run,rfl⟩ := eligible_exists available b ((t.domain_iff c q).mp h).1
  exact ⟨e,run,rfl,complete.exact_answers sound run h⟩

#print axioms Theory.domain_iff
#print axioms Theory.rdf_domain
#print axioms Run.return_iff
#print axioms eligible_exists
#print axioms Complete.terminating
#print axioms completeOn_iff
#print axioms Terminating.finite
#print axioms Must.error
#print axioms Terminating.no_failure
#print axioms complete_iff
#print axioms Terminating.decides
#print axioms Terminating.complete_rdf
#print axioms Must.agree
#print axioms Complete.exact_answers
#print axioms Complete.witness
end L4Factoidal.OWL.Conformance.CheckerContract
