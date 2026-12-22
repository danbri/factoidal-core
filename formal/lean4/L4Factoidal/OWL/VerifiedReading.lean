/-
OWL 2 Conformance (2012) §3.1.2. Pair a definite result with a
consistency check on the required document, in one Direct Semantics
vocabulary. A test may have two normative readings. Each application
of these theorems concerns just one of them.

Neither a syntactic error nor an unknown answer supplies a premise
to these theorems. The separate response rules in VerifiedDirect
still give failures priority.
-/
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.VerifiedConditions
import L4Factoidal.OWL.JointScope

namespace L4Factoidal.OWL.Mapping.Resolve.Verified
open L4Factoidal.RDF Struct Struct.Structural Conformance Profiles.Identification

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
  {p q : Ontology} {limits : Finite.Limits} {b c : Bool}

/-- The list seen by the client enumerates the relevant axiom set.
A reading may be a standalone document or a projection of a family. -/
structure Reading (doc : Ontology) (theory : DS.Ontology) : Prop where
  scope : StructuralCheck.InScope v doc
  axioms : doc.written.axioms = theory

theorem standalone {g : List Triple} (fetch : WfIri → Option GraphDen)
    (mapped : Checked.read g = some p) (scope : StructuralCheck.InScope v p) :
    Maps fetch (.ofList g) (ofDeclarations []) (p.denote axiomId annotationId) ∧
      Reading v p p.written.axioms :=
  ⟨Checked.read_sound mapped fetch,scope,rfl⟩

theorem resolved {r : Retrieval} {start : WfIri} (out : Result r start)
    (scope : StructuralCheck.InScope v out.logical) :
    Reading v out.logical (out.family.axiomSet out.root) :=
  ⟨scope,out.logical_eq⟩

/-- The Functional-Style Syntax client stops at DirectCheck. Its
definite answers are the very same answers used below. -/
theorem retains_consistency (limits : Finite.Limits)
    (h : (DirectCheck.consistency p).answer = some b) :
    (check limits p none).answer = some b :=
  ((check limits p none).retains h).1

theorem retains_entailment (limits : Finite.Limits)
    (h : (DirectCheck.entailment p q).answer = some b) :
    (check limits p (some q)).answer = some b := by
  apply And.left ((check limits p (some q)).retains (b := b) ?_)
  change (Direct.entailment p q).answer = some b
  simp [Direct.entailment,h,Direct.Evidence.answer]

/-- No presumption that a recorded "consistency test" actually has
a model. A definite false answer also has a semantic interpretation. -/
theorem Reading.consistency_iff {P : DS.Ontology} (r : Reading v p P)
    (laws : (Direct.consistency p).requires D)
    (extra : ∀ e ∈ (check limits p none).extra, e.requires D)
    (answer : (check limits p none).answer = some b) :
    b = true ↔ DS.Satisfiable v P := by
  rw [← r.axioms]
  exact (consistency_written v r.scope laws extra answer).2

theorem Reading.entailment_iff {P Q : DS.Ontology} (rp : Reading v p P) (rq : Reading v q Q)
    (laws : (Direct.entailment p q).requires D)
    (answer : (check limits p (some q)).answer = some b) :
    b = true ↔ DS.Entails v P Q := by
  rw [← rp.axioms, ← rq.axioms]
  exact (entailment_written v rp.scope rq.scope laws answer).2.2

variable {input : Purpose → DS.Ontology}

/-- An entailment proof alone might be vacuous. -/
theorem positive_iff (rp : Reading v p (input .premise)) (rq : Reading v q (input .conclusion))
    (laws : (Direct.entailment p q).requires D)
    (side : (Direct.consistency p).requires D)
    (extra : ∀ e ∈ (check limits p none).extra, e.requires D)
    (answer : (check limits p (some q)).answer = some b)
    (model : (check limits p none).answer = some c) :
    Task.ValidReading v .positive input ↔ c = true ∧ b = true :=
  (Task.positive_iff v input).trans
    (and_congr (rp.consistency_iff v side extra model).symm
      (rp.entailment_iff v rq laws answer).symm)

/-- Here it is the non-conclusion that must be checked independently.
A model refuting it is insufficient to show it has a model of its own. -/
theorem negative_iff (rp : Reading v p (input .premise)) (rq : Reading v q (input .nonConclusion))
    (laws : (Direct.entailment p q).requires D)
    (side : (Direct.consistency q).requires D)
    (extra : ∀ e ∈ (check limits q none).extra, e.requires D)
    (answer : (check limits p (some q)).answer = some b)
    (model : (check limits q none).answer = some c) :
    Task.ValidReading v .negative input ↔ c = true ∧ b = false := by
  rw [Task.negative_iff, ← rq.consistency_iff v side extra model,
      ← rp.entailment_iff v rq laws answer, Bool.not_eq_true]

/-! A sufficient way of discharging the assumptions in the positive
results. The scope checks need no hypothesised DL classification.
For a resolved document use `out.logical_eq` for the axiom equality. -/
section Joint
open RdfBased.JointDatatypes

variable (o : Options)

private theorem model_laws (ans : (check limits p none).answer = some true) :
    (Direct.consistency p).requires (direct o) := by
  apply ((Direct.consistency p).joint_iff o).mpr
  intro clash
  have first : (check limits p none).prior.answer = some false := by
    change (Direct.consistency p).answer = some false
    rw [clash]
    rfl
  rw [((check limits p none).retains first).1] at ans
  contradiction

/-- The only certificate adding a map condition on this interpretation
is a negative answer justified by the pattern clash rule. Even a
consistency test which disagrees with the catalogue has a meaning. -/
theorem joint_consistency_iff
    (hp : JointScope.Met o (JointScope.requirements p))
    (ep : p.written.axioms = input .premise)
    (law : Direct.consistency p = .existing (.conditional .patternClash) → Supports o.patterns)
    (answer : (check limits p none).answer = some b) :
    (Task.ValidReading (JointScope.vocab o) .consistency input ↔ b = true) ∧
    (Task.ValidReading (JointScope.vocab o) .inconsistency input ↔ b = false) := by
  have read : Reading (JointScope.vocab o) p (input .premise) :=
    ⟨JointScope.scope o hp,ep⟩
  have result := read.consistency_iff (JointScope.vocab o)
    (((Direct.consistency p).joint_iff o).mpr law) (fun e _ => e.joint o) answer
  exact ⟨result.symm, (not_congr result.symm).trans (Iff.of_eq (Bool.not_eq_true b))⟩

/-- The joint reference map supports both certificates. The
certificates add no pattern assumption beyond those of the inputs. -/
theorem joint_positive_of_met
    (hp : JointScope.Met o (JointScope.requirements p)) (hq : JointScope.Met o (JointScope.requirements q))
    (ep : p.written.axioms = input .premise) (eq : q.written.axioms = input .conclusion)
    (answer : (check limits p (some q)).answer = some true)
    (model : (check limits p none).answer = some true) :
    Task.ValidReading (DL.allNames (direct o)) .positive input :=
  (positive_iff (DL.allNames (direct o)) (input := input)
    ⟨JointScope.scope o hp, ep⟩ ⟨JointScope.scope o hq, eq⟩
    (((Direct.entailment p q).joint_iff o).mpr (fun h => (entailment_no_pattern p q h).elim))
    (model_laws o model) (fun e _ => e.joint o) answer model).mpr ⟨rfl,rfl⟩

theorem joint_negative_of_met
    (hp : JointScope.Met o (JointScope.requirements p)) (hq : JointScope.Met o (JointScope.requirements q))
    (ep : p.written.axioms = input .premise) (eq : q.written.axioms = input .nonConclusion)
    (answer : (check limits p (some q)).answer = some false)
    (model : (check limits q none).answer = some true) :
    Task.ValidReading (DL.allNames (direct o)) .negative input :=
  (negative_iff (DL.allNames (direct o)) (input := input)
    ⟨JointScope.scope o hp, ep⟩ ⟨JointScope.scope o hq, eq⟩
    (((Direct.entailment p q).joint_iff o).mpr (fun h => (entailment_no_pattern p q h).elim))
    (model_laws o model) (fun e _ => e.joint o) answer model).mpr ⟨rfl,rfl⟩

theorem joint_positive
    (hp : JointScope.check p = true) (hq : JointScope.check q = true)
    (ep : p.written.axioms = input .premise) (eq : q.written.axioms = input .conclusion)
    (answer : (check limits p (some q)).answer = some true)
    (model : (check limits p none).answer = some true) :
    Task.ValidReading (DL.allNames (direct o)) .positive input :=
  joint_positive_of_met o (JointScope.of_check o hp) (JointScope.of_check o hq) ep eq answer model

theorem joint_negative
    (hp : JointScope.check p = true) (hq : JointScope.check q = true)
    (ep : p.written.axioms = input .premise) (eq : q.written.axioms = input .nonConclusion)
    (answer : (check limits p (some q)).answer = some false)
    (model : (check limits q none).answer = some true) :
    Task.ValidReading (DL.allNames (direct o)) .negative input :=
  joint_negative_of_met o (JointScope.of_check o hp) (JointScope.of_check o hq) ep eq answer model

end Joint

#print axioms joint_consistency_iff
#print axioms joint_positive_of_met
#print axioms joint_negative_of_met
#print axioms joint_positive
#print axioms joint_negative
#print axioms standalone
#print axioms resolved
#print axioms retains_consistency
#print axioms retains_entailment
#print axioms Reading.consistency_iff
#print axioms Reading.entailment_iff
#print axioms positive_iff
#print axioms negative_iff
end L4Factoidal.OWL.Mapping.Resolve.Verified
