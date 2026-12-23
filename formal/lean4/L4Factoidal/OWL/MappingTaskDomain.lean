/-
OWL 2 Structural Specification §3.6, Mapping §3 and Conformance
§§2.1.1, 2.2.1 and 3.1.2 (2012).
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

The Direct question needs a reading of each required input. This
condition is independent of test status and of the behaviour of a
particular reader. A syntax or CP 1–5 obstruction is sufficient for
failure. CP 6 and semantic validity still require separate proofs.
-/
import L4Factoidal.OWL.MappingFirstTasks
import L4Factoidal.OWL.MappingInputFailure

namespace L4Factoidal.OWL.Mapping.FirstReading
open L4Factoidal.RDF Struct Conformance Profiles.Identification

variable {Id V : Type} {r : FirstReading} {d : RdfInput Id}
    {D : DS.DatatypeMap V}

/-- The input cannot supply even a syntactically valid RDF/XML
document with a CP 1–5 population at this retrieval snapshot. -/
def Blocked (r : FirstReading) (d : RdfInput Id) : Prop :=
  ¬ (d.xml ∧ ∃ (F : Index Id) (root : Id) (doc : Id → StructuralOntology),
    F.resolve = d.resolve ∧ r.Populated F d.fetch d.start root doc)

theorem blocked_iff (same : r.Agrees d) :
    r.Blocked d ↔ ¬ d.xml ∨ d.PopulationFailure := by
  simp only [Blocked, RdfInput.PopulationFailure, same _ _ _]
  by_cases h : d.xml <;> simp [h]

theorem blocked_iriOrBlank :
    Blocked .iriOrBlank d ↔ ¬ d.xml ∨ d.PopulationFailure :=
  blocked_iff (fun F root doc => populated_iriOrBlank F d.start root doc)

theorem Blocked.of_syntax (bad : ¬ d.xml) : r.Blocked d := fun h => bad h.1

theorem Blocked.of_population (bad : d.PopulationFailure) (same : r.Agrees d) :
    r.Blocked d := (blocked_iff same).mpr (.inr bad)

/-- Language classification.
Says: excluding DL at any stage also excludes EL, QL and RL.
Does not say: failure of a parser establishes such an exclusion. -/
theorem language_of_no_dl (no : ¬ (r.document d D).inLanguage .dl) (l : Language) :
    (r.document d D).inLanguage l ↔ d.xml ∧ l = .full := by
  cases l <;> simp [OWL2Document.inLanguage, document] <;>
    intro xml pop <;> exact (no ⟨xml,pop⟩).elim

/-- Checker domain.
Says: the RL checker can take Full input under RDF-Based Semantics
even when membership in the RL profile is impossible.
Does not say: every implementation can decide the question. -/
theorem accepts_of_no_dl (no : ¬ (r.document d D).inLanguage .dl)
    (c : Checker) (s : Semantics) :
    c.accepts s (r.document d D) ↔
      d.xml ∧ s = .rdfBased ∧ (c = .full ∨ c = .rl) := by
  rw [Checker.accepts, language_of_no_dl no, language_of_no_dl no]
  cases c <;> cases s <;> simp [Checker.input]

theorem Blocked.no_dl (bad : r.Blocked d) (D : DS.DatatypeMap V) :
    ¬ (r.document d D).inLanguage .dl := by
  rintro ⟨ok,F,root,S,res,pop,_⟩
  exact bad ⟨ok,F,root,_,res,pop⟩

/-- In particular an invalid RDF/XML syntax fails even Full. A
well-formed RDF/XML document can remain Full when CP 2 or CP 3 fails. -/
theorem Blocked.language_iff (bad : r.Blocked d) (D : DS.DatatypeMap V) (l : Language) :
    (r.document d D).inLanguage l ↔ d.xml ∧ l = .full :=
  language_of_no_dl (bad.no_dl D) l

theorem Blocked.accepts_iff (bad : r.Blocked d) (D : DS.DatatypeMap V)
    (c : Checker) (s : Semantics) :
    c.accepts s (r.document d D) ↔
      d.xml ∧ s = .rdfBased ∧ (c = .full ∨ c = .rl) :=
  accepts_of_no_dl (bad.no_dl D) c s

variable {I : Purpose → Type} {docs : ∀ role, RdfInput (I role)}
    {t : Task} {v : DS.Vocabulary D}

/-- Consistency and inconsistency use only the premise. An entailment
needs its own conclusion or non-conclusion, with its own resolution. -/
def TaskBlocked (r : FirstReading) (t : Task) (docs : ∀ role, RdfInput (I role)) : Prop :=
  ∃ role, t.uses role ∧ r.Blocked (docs role)

theorem taskBlocked_iff :
    r.TaskBlocked t docs ↔ r.Blocked (docs .premise) ∨
      ∃ goal, t.goal = some goal ∧ r.Blocked (docs goal) := by
  constructor
  · rintro ⟨role,rfl | h,bad⟩
    · exact .inl bad
    · exact .inr ⟨role,h,bad⟩
  · rintro (bad | ⟨role,h,bad⟩)
    · exact ⟨_,.inl rfl,bad⟩
    · exact ⟨role,.inr h,bad⟩

/-- A failure at one required role suffices even if other roles have
no comparison evidence. -/
theorem TaskBlocked.of_population {role : Purpose} (used : t.uses role)
    (bad : (docs role).PopulationFailure) (same : r.Agrees (docs role)) :
    r.TaskBlocked t docs :=
  ⟨role,used,Blocked.of_population bad same⟩

/-- There is no usable Direct question at this syntax. This is
stronger than observing that the expected label lacks a proof. -/
theorem TaskBlocked.no_direct (bad : r.TaskBlocked t docs) (D : DS.DatatypeMap V)
    (c : Checker) :
    ¬ ∀ role, t.uses role → c.accepts .direct (r.document (docs role) D) := by
  obtain ⟨role,used,stop⟩ := bad
  intro all
  cases ((stop.accepts_iff D c .direct).mp (all role used)).2.1

theorem TaskBlocked.no_inputs (bad : r.TaskBlocked t docs) (v : DS.Vocabulary D) :
    ¬ ∃ O : Purpose → DS.Ontology, ∀ role, t.uses role → r.DLInput (docs role) v (O role) := by
  obtain ⟨role,used,stop⟩ := bad
  rintro ⟨O,ok⟩
  have dl := (ok role used).dl
  exact (show Language.dl ≠ .full by decide) ((stop.language_iff D .dl).mp dl).2

theorem TaskBlocked.no_task (bad : r.TaskBlocked t docs) (v : DS.Vocabulary D) :
    ¬ ∃ O, r.DLTask v t docs O :=
  fun ⟨O,ok⟩ => bad.no_inputs v ⟨O,ok.1⟩

/-- If the XML itself is valid, the Full and RL checker classes
retain their syntactic input obligation, even on an input which
cannot have a Direct reading. No obligation to give a particular
semantic answer follows. -/
theorem TaskBlocked.syntax_iff (bad : r.TaskBlocked t docs) (D : DS.DatatypeMap V)
    (c : Checker) :
    (∀ role, t.uses role → (r.document (docs role) D).inLanguage c.input) ↔
    (∀ role, t.uses role → (docs role).xml) ∧ (c = .full ∨ c = .rl) := by
  constructor
  · intro ok
    obtain ⟨role,used,stop⟩ := bad
    have full := ((stop.language_iff D _).mp (ok role used)).2
    have kinds : c = .full ∨ c = .rl := by
      cases c <;> simp [Checker.input] at full ⊢
    refine ⟨?_,kinds⟩
    rcases kinds with rfl | rfl <;> exact ok
  · rintro ⟨xml,rfl | rfl⟩ <;> exact xml

#print axioms blocked_iff
#print axioms blocked_iriOrBlank
#print axioms language_of_no_dl
#print axioms accepts_of_no_dl
#print axioms Blocked.no_dl
#print axioms Blocked.language_iff
#print axioms Blocked.accepts_iff
#print axioms taskBlocked_iff
#print axioms TaskBlocked.of_population
#print axioms TaskBlocked.no_direct
#print axioms TaskBlocked.no_inputs
#print axioms TaskBlocked.no_task
#print axioms TaskBlocked.syntax_iff
end L4Factoidal.OWL.Mapping.FirstReading
