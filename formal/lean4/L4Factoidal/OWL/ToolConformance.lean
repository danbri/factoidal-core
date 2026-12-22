/-
OWL 2 Conformance §§2.1, 2.2.1–2, and first edition §2.3.
https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Conditions on publication, datatype references, and sets of query
answers. The relations are independent of the document store, parser,
query language, candidate enumeration and resource budget.
-/
import L4Factoidal.OWL.ConformanceSpec

namespace L4Factoidal.OWL.Conformance

/-- The first edition contains a time-dependent normative reference.
XSD 1.1 Part 2 became a Recommendation on 5 April 2012. The historical
first case is unavailable for the second edition. -/
inductive OWL2Reference where
  | firstBeforeXSD11 | firstAfterXSD11 | second
  deriving DecidableEq

def OWL2Reference.edition : OWL2Reference → Edition
  | .firstBeforeXSD11 | .firstAfterXSD11 => .owl2009
  | .second => .owl2012

/-- Classify a feature referenced by OWL 2 according to whether XSD 1.0
already specified it. A normative reference need not require every tool
to implement the feature, e.g. a profile can exclude a datatype. -/
inductive XSDReference where
  | normative10 | optionalInformative | normative11
  deriving DecidableEq

def OWL2Reference.xsd : OWL2Reference → Bool → XSDReference
  | .firstBeforeXSD11, true => .normative10
  | .firstBeforeXSD11, false => .optionalInformative
  | .firstAfterXSD11, _ | .second, _ => .normative11

theorem OWL2Reference.optional_iff (r : OWL2Reference) (in10 : Bool) :
    r.xsd in10 = .optionalInformative ↔ r = .firstBeforeXSD11 ∧ in10 = false := by
  cases r <;> cases in10 <;> simp [xsd]

theorem OWL2Reference.checker_language (r : OWL2Reference) (c : Checker) :
    r.edition.hasLanguage c.input := by
  cases r <;> cases c <;> simp [edition, Edition.hasLanguage, Checker.input]

/-- §2.1. Publishing is conditional on serialisability and capability
on request. It imposes no duty to provide a different serialisation.
The dual input requirement is part of Checker.interfaceObligations. -/
def Publication {O : Type} (publishes serialisable canPublishRdfXml : O → Prop) : Prop :=
  ∀ o, publishes o → serialisable o → canPublishRdfXml o

namespace Query
variable {O Tuple : Type}

/-- §2.2.2. A tuple may be heterogeneous, with one component per
variable. `substitute` performs the simultaneous well-typed substitution
Q[x/t]. Use the chosen model theory to interpret each resulting goal.
The answer set has neither order nor multiplicity. -/
def Answers (entails : O → O → Prop) (premise : O) (substitute : Tuple → O) : Tuple → Prop :=
  fun t => entails premise (substitute t)

def Sound (answers reported : Tuple → Prop) : Prop := ∀ t, reported t → answers t
def Complete (answers reported : Tuple → Prop) : Prop := ∀ t, answers t → reported t

theorem exact_iff (answers reported : Tuple → Prop) :
    Sound answers reported ∧ Complete answers reported ↔ reported = answers := by
  constructor
  · rintro ⟨s,c⟩
    exact funext fun t => propext ⟨s t, c t⟩
  · rintro rfl
    exact ⟨fun _ h => h, fun _ h => h⟩

/-- The RL/RDF exception to the completeness recommendation requires
the rule regime, both RL documents, and the extra conditions of PR1.
The Direct Semantics branch has no such restriction. -/
def shouldComplete (checker : Checker) (sem : Semantics)
    (usesRules ontologyRL queryRL pr1 : Prop) : Prop :=
  match checker, sem with
  | .rl, .rdfBased => usesRules ∧ ontologyRL ∧ queryRL ∧ pr1
  | _, _ => True

/-- The warning refers to possible Unknown responses. It need not
assert that there is an actual missing tuple. The recommendations are
distinct from the checker MUST conditions on individual responses. -/
def Recommendations (checker : Checker) (sem : Semantics)
    (usesRules ontologyRL queryRL pr1 mayReturnUnknown warned : Prop)
    (answers reported : Tuple → Prop) : Prop :=
  Sound answers reported ∧
  (shouldComplete checker sem usesRules ontologyRL queryRL pr1 → Complete answers reported) ∧
  (mayReturnUnknown → warned)

theorem direct_exact {c : Checker} {r o q p u w : Prop} {answers reported : Tuple → Prop}
    (ok : Recommendations c .direct r o q p u w answers reported) :
    reported = answers := by
  exact (exact_iff ..).mp ⟨ok.1, ok.2.1 (by cases c <;> trivial)⟩

/-- Abstract graph of a tuple-by-tuple entailment check. Only examined
tuples contribute results. E.g. an active-domain enumeration may fail
to cover all answers in a larger tuple universe. -/
def Reported (examined : Tuple → Prop) (response : Tuple → Answer) : Tuple → Prop :=
  fun t => examined t ∧ response t = .definite true

/-- On a specific enumeration, an actual Unknown is always evidence of
possibility. Other runs or choices of algorithm may supply further
evidence even when all the observed responses happened to be definite. -/
def RunRecommendations (checker : Checker) (sem : Semantics)
    (usesRules ontologyRL queryRL pr1 otherRisk warned : Prop)
    (answers examined : Tuple → Prop) (response : Tuple → Answer) : Prop :=
  Recommendations checker sem usesRules ontologyRL queryRL pr1
    (otherRisk ∨ ∃ t, examined t ∧ response t = .unknown)
    warned answers (Reported examined response)

theorem warned_of_unknown {checker : Checker} {sem : Semantics} {r o q p u w : Prop}
    {answers examined : Tuple → Prop} {response : Tuple → Answer}
    (ok : RunRecommendations checker sem r o q p u w answers examined response)
    {t : Tuple} (tested : examined t) (unknown : response t = .unknown) : w :=
  ok.2.2 (.inr ⟨t,tested,unknown⟩)

variable {answers examined : Tuple → Prop} {response : Tuple → Answer}
    {failure : Tuple → Option Failure}
    (must : ∀ t, examined t → (response t).meetsMust (answers t) (failure t))
include must

theorem reported_sound : Sound answers (Reported examined response) :=
  fun t h => (must t h.1).2.1 h.2

/-- A missing answer can only be outside the enumeration or receive
Unknown or Error. A sound False response rules out this tuple. -/
theorem missed_iff (t : Tuple) (ha : answers t) :
    ¬ Reported examined response t ↔
      ¬ examined t ∨ response t = .unknown ∨ response t = .error := by
  constructor
  · intro absent
    by_cases h : examined t
    · have no := (must t h).2.2
      cases eq : response t with
      | unknown => exact .inr (.inl rfl)
      | error => exact .inr (.inr rfl)
      | definite b =>
        cases b
        · exact (no eq ha).elim
        · exact (absent ⟨h,eq⟩).elim
    · exact .inl h
  · rintro (out | u | e) ⟨ht,ok⟩
    · exact out ht
    · rw [u] at ok; contradiction
    · rw [e] at ok; contradiction

theorem exact_of_complete (covered : ∀ t, answers t → examined t)
    (decides : CompleteOn examined response) : Reported examined response = answers := by
  apply (exact_iff ..).mp
  refine ⟨reported_sound must, ?_⟩
  intro t h
  have inside := covered t h
  obtain ⟨b,hb⟩ := decides t inside
  cases b
  · exact ((must t inside).2.2 hb h).elim
  · exact ⟨inside,hb⟩

#print axioms warned_of_unknown
#print axioms reported_sound
#print axioms missed_iff
#print axioms exact_of_complete
#print axioms direct_exact
end Query

#print axioms OWL2Reference.optional_iff
#print axioms OWL2Reference.checker_language

end L4Factoidal.OWL.Conformance
