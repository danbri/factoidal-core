/-
OWL 2 Mapping to RDF Graphs, second edition, §3.2.5.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

A parsing step commits to one match. Annotation priority is global
across the remaining graph. Sharing a main or side triple between
matches is observable because the first step removes that triple.
-/
import L4Factoidal.OWL.MappingExpressions
import L4Factoidal.OWL.MappingBinaryAxioms
import L4Factoidal.OWL.MappingCompoundAxioms

namespace L4Factoidal.OWL.Mapping.Axioms
open L4Factoidal.RDF Struct Struct.Structural

abbrev Result := AxiomId → Prop

def insertId (x : AxiomId) (xs : Result) : Result := fun y => y = x ∨ xs y

def Table16 (a : Assignments) (r : Occurrence) (side : GraphDen) : Prop :=
  (Binary a r ∧ side = ∅) ∨ Compound a r side

structure Pattern where
  row : Occurrence
  side : GraphDen
  source : Option Subject

/-- A direct carrier is a feature of four productions. Before DL
vocabulary checks the same type triple could instead be read as an
ordinary assertion, for example by declaring AllDifferent a class. -/
def Pattern.direct (m : Pattern) : Option Subject :=
  (carrier m.row.main).bind fun x =>
    match m.row.body with
    | .disjointClasses .. | .disjointObjectProperties .. | .disjointDataProperties ..
    | .differentIndividuals .. | .negativeObjectPropertyAssertion ..
    | .negativeDataPropertyAssertion .. => some x
    | _ => none

def Pattern.extra (m : Pattern) : GraphDen :=
  match m.direct, m.source with
  | none, some (.bnode b) => frame owlAxiom b m.row.main
  | _, _ => ∅

def Pattern.triples (m : Pattern) : GraphDen :=
  {m.row.main} ∪ (m.side ∪ m.extra)

def Pattern.result (m : Pattern) (ann : ANN.Store) : AxiomId :=
  decorateId (get ann m.source) (axiomId m.row.body)

/-- An explicit Table 17 frame takes priority even if no annotation
has been collected on it. A direct carrier and a plain type triple
are the same pattern when its ANN is empty. -/
def Pattern.annotated (m : Pattern) (ann : ANN.Store) : Prop :=
  match m.direct with
  | none => m.source ≠ none
  | some x => ∃ a, ann x a

def Matches (a : Assignments) (g : GraphDen) (m : Pattern) : Prop :=
  Table16 a m.row m.side ∧ Via g m.row.main m.direct m.source ∧ m.triples ⊆ g

def Next (a : Assignments) (ann : ANN.Store) (g : GraphDen) (m : Pattern) : Prop :=
  Matches a g m ∧ (m.annotated ann ∨ ∀ n, Matches a g n → ¬ n.annotated ann)

/-- Tables 16 and 17 are exhausted before applying Table 18. -/
inductive Run (a : Assignments) (ann : ANN.Store) : GraphDen → Result → GraphDen → Prop where
  | done {g} : (∀ m, ¬ Matches a g m) → Run a ann g (fun _ => False) g
  | step {g m xs r} : Next a ann g m → Run a ann (remove g m.triples) xs r →
      Run a ann g (insertId (m.result ann) xs) r

/-- The Table 18 phase has no escape for unrecognised triples. -/
inductive LegacyRun (a : Assignments) : GraphDen → Result → Prop where
  | done : LegacyRun a ∅ (fun _ => False)
  | step {g row side xs} : Legacy a row side → ({row.main} ∪ side : GraphDen) ⊆ g →
      LegacyRun a (remove g ({row.main} ∪ side)) xs →
      LegacyRun a g (insertId (axiomId row.body) xs)

variable {a : Assignments} {ann : ANN.Store} {g r : GraphDen} {m n : Pattern} {xs : Result}

theorem Next.priority (h : Next a ann g m) (ok : Matches a g n) (hn : n.annotated ann) :
    m.annotated ann :=
  h.2.resolve_right fun no => no n ok hn

theorem Matches.removes (h : Matches a g m) :
    m.row.main ∈ g ∧ m.row.main ∉ remove g m.triples :=
  ⟨h.2.2 (.inl rfl), fun hx => hx.2 (.inl rfl)⟩

theorem Matches.output (h : Matches a g m) (ann : ANN.Store)
    (same : m.direct = carrier m.row.main) :
    Output ⟨g, ann⟩ (fun row => ∃ side, Table16 a row side)
      (m.result ann) :=
  ⟨m.row, m.source, ⟨m.side,h.1⟩, by rw [Source, ← same]; exact h.2.1, rfl⟩

theorem Run.subset (h : Run a ann g xs r) : r ⊆ g := by
  induction h with
  | done => exact fun _ h => h
  | step _ _ ih => exact fun _ h => (ih h).1

theorem Run.exhausted (h : Run a ann g xs r) : ∀ m, ¬ Matches a r m := by
  induction h with
  | done stop => exact stop
  | step _ _ ih => exact ih

/-- Every triple missing from the residual belonged to a matched
pattern whose axiom is actually present in the result. -/
theorem Run.accounted (h : Run a ann g xs r) {t : Triple} (mem : t ∈ g) (gone : t ∉ r) :
    ∃ m : Pattern, Table16 a m.row m.side ∧ t ∈ m.triples ∧ m.triples ⊆ g ∧ xs (m.result ann) := by
  induction h with
  | done => contradiction
  | @step g m ys r ok _ ih =>
    by_cases hm : t ∈ m.triples
    · exact ⟨m, ok.1.1, hm, ok.1.2.2, .inl rfl⟩
    · obtain ⟨n,k,h,sub,res⟩ := ih ⟨mem,hm⟩ gone
      exact ⟨n,k,h,fun _ u => (sub u).1, .inr res⟩

theorem LegacyRun.accounted (h : LegacyRun a g xs) {t : Triple} (mem : t ∈ g) :
    ∃ row side, Legacy a row side ∧ t ∈ ({row.main} ∪ side : GraphDen) ∧
      ({row.main} ∪ side : GraphDen) ⊆ g ∧ xs (axiomId row.body) := by
  induction h with
  | done => exact False.elim mem
  | @step g row side ys ok sub _ ih =>
    by_cases hm : t ∈ ({row.main} ∪ side : GraphDen)
    · exact ⟨row,side,ok,hm,sub,.inl rfl⟩
    · obtain ⟨n,s,k,h,l,res⟩ := ih ⟨mem,hm⟩
      exact ⟨n,s,k,h,fun _ u => (l u).1,.inr res⟩

#print axioms Next.priority
#print axioms Matches.removes
#print axioms Matches.output
#print axioms Run.exhausted
#print axioms Run.accounted
#print axioms LegacyRun.accounted

end L4Factoidal.OWL.Mapping.Axioms
