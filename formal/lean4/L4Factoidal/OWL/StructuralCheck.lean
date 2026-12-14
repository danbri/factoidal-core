/-
Checked observations on parsed OWL documents, separate from the
mathematical definitions in OWL.DirectSemantics. This small client
tests concrete interpretations, explicit clashes and a few sufficient
conditions for entailment. Unrecognised cases stay unknown.

A document must have no direct imports. Scope and DL well-formedness
are premises for an OWL 2 reading of the parsed trees. The proofs are
about the logical content of those trees, not parser correctness.
-/
import L4Factoidal.OWL.StructureModelRefinement
import L4Factoidal.OWL.SingletonWitness
import L4Factoidal.OWL.EmptyWitness
import L4Factoidal.OWL.AssertionWitness
import L4Factoidal.OWL.ObjectCardinalityConsequences
import L4Factoidal.OWL.ObjectClashes
import L4Factoidal.OWL.ObjectConsequences
import L4Factoidal.OWL.ClassDisjointness
import L4Factoidal.OWL.SubclassClash
import L4Factoidal.OWL.DataClashes
import L4Factoidal.OWL.DisjointConsequences
import L4Factoidal.OWL.SeparationWitness
import L4Factoidal.OWL.KeyConsequences

namespace L4Factoidal.OWL.StructuralCheck
open Struct

inductive Evidence where
  | singletonModel | emptyExtensions | assertionModel | clash | consequence | countermodel | unknown
  deriving DecidableEq, Repr

def Evidence.answer : Evidence → Option Bool
  | .singletonModel | .emptyExtensions | .assertionModel | .consequence => some true
  | .clash | .countermodel => some false
  | .unknown => none

private def clashes (xs : List Axiom) : Bool :=
  ObjectClashes.check xs || DataClashes.check xs || ClassDisjointness.clash xs ||
    KeyConsequences.clash xs || SubclassClash.check xs

private def follows (xs ys : List Axiom) : Bool :=
  ObjectConsequences.check xs ys || DisjointConsequences.check xs ys ||
    ClassDisjointness.check xs ys || KeyConsequences.check xs ys ||
    ObjectCardinalityConsequences.check xs ys

def consistency (o : Ontology) : Evidence :=
  if !o.imports.isEmpty then .unknown
  else if clashes o.axioms then .clash
  else if SingletonWitness.check o.axioms then .singletonModel
  else if EmptyWitness.check o.axioms then .emptyExtensions
  else if AssertionWitness.check o.axioms then .assertionModel
  else .unknown

def entailment (p q : Ontology) : Evidence :=
  if !p.imports.isEmpty || !q.imports.isEmpty then .unknown
  else if follows p.axioms q.axioms then .consequence
  else if SeparationWitness.check p.axioms q.axioms then .countermodel
  else .unknown

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

/-- In particular this puts the denotation of every named subject or
object used for a key in NAMED. Names outside the vocabulary have no
such guarantee. -/
def InScope (o : Ontology) : Prop :=
  ∀ a, o.written.axioms a → DS.Scope.axiom v a

theorem consistency_sound {o : Ontology} {b : Bool}
    (scope : InScope v o)
    (h : (consistency o).answer = some b) :
    o.imports = [] ∧ (b = true ↔ DS.Satisfiable v o.written.axioms) := by
  unfold consistency at h
  split at h
  · contradiction
  · rename_i localOnly
    refine ⟨by simpa using localOnly, ?_⟩
    split at h
    · rename_i clash
      cases h
      refine iff_of_false (by decide) ?_
      simp only [clashes, Bool.or_eq_true] at clash
      rcases clash with (((obj | dt) | cls) | key) | sub
      · exact ObjectClashes.sound v obj
      · exact DataClashes.sound v dt
      · exact ClassDisjointness.clash_sound v cls
      · exact KeyConsequences.clash_sound v scope key
      · exact SubclassClash.sound v sub
    · split at h
      · rename_i singleton
        cases h
        exact iff_of_true rfl (SingletonWitness.sound v singleton)
      · split at h
        · rename_i vacant
          cases h
          exact iff_of_true rfl (EmptyWitness.sound v vacant)
        · split at h
          · rename_i assertions
            cases h
            exact iff_of_true rfl (AssertionWitness.sound v assertions)
          · contradiction

theorem entailment_sound {p q : Ontology} {b : Bool}
    (scope : InScope v p)
    (h : (entailment p q).answer = some b) :
    p.imports = [] ∧ q.imports = [] ∧
    (b = true ↔ DS.Entails v p.written.axioms q.written.axioms) := by
  unfold entailment at h
  split at h
  · contradiction
  · rename_i localOnly
    simp at localOnly
    refine ⟨localOnly.1, localOnly.2, ?_⟩
    split at h
    · rename_i ans
      cases h
      refine iff_of_true rfl ?_
      simp only [follows, Bool.or_eq_true] at ans
      rcases ans with (((obj | disjoint) | cls) | key) | more
      · exact ObjectConsequences.sound v obj
      · exact DisjointConsequences.sound v disjoint
      · exact ClassDisjointness.sound v cls
      · exact KeyConsequences.sound v scope key
      · exact ObjectCardinalityConsequences.sound v more
    · split at h
      · rename_i separated
        cases h
        exact iff_of_false (by decide) (SeparationWitness.sound v separated)
      · contradiction

/-- Observing the same structural axioms is sufficient for transporting
a definite verdict. The recognition procedures may differ in coverage. -/
theorem transport {o p : Ontology} {b : Bool}
    (scope : InScope v o)
    (h : (consistency o).answer = some b) (localOnly : p.imports = [])
    (same : o.structural.axioms = p.structural.axioms) :
    p.imports = [] ∧ (b = true ↔ DS.Satisfiable v p.written.axioms) :=
  ⟨localOnly, (consistency_sound v scope h).2.trans
    (DS.equivalent_equisatisfiable v (Ontology.equivalent_local v same))⟩

theorem transport_entailment {p q p' q' : Ontology} {b : Bool}
    (scope : InScope v p)
    (h : (entailment p q).answer = some b) (lp : p'.imports = []) (lq : q'.imports = [])
    (sp : p.structural.axioms = p'.structural.axioms)
    (sq : q.structural.axioms = q'.structural.axioms) :
    p'.imports = [] ∧ q'.imports = [] ∧
    (b = true ↔ DS.Entails v p'.written.axioms q'.written.axioms) := by
  have left := Ontology.equivalent_local v sp
  have right := Ontology.equivalent_local v sq
  refine ⟨lp, lq, (entailment_sound v scope h).2.2.trans ?_⟩
  exact ⟨fun e => DS.entails_trans v left.2 (DS.entails_trans v e right.1),
    fun e => DS.entails_trans v left.1 (DS.entails_trans v e right.2)⟩

/-! ## Questions over a shared reference datatype map and vocabulary -/

variable {standard : DS.DatatypeMap V} (C : DS.Context standard)

def theory (o : Ontology) (scope : InScope C.vocab o) : C.Theory :=
  ⟨o.written.axioms, scope⟩

theorem consistency_context {o : Ontology} {b : Bool}
    (scope : InScope C.vocab o) (h : (consistency o).answer = some b) :
    o.imports = [] ∧ (b = true ↔ C.Consistent (theory C o scope)) :=
  consistency_sound C.vocab scope h

theorem entailment_context {p q : Ontology} {b : Bool}
    (sp : InScope C.vocab p) (sq : InScope C.vocab q)
    (h : (entailment p q).answer = some b) :
    p.imports = [] ∧ q.imports = [] ∧
    (b = true ↔ C.Consequence (theory C p sp) (theory C q sq)) :=
  entailment_sound C.vocab sp h

private def external : Ontology := { imports := [⟨"urn:example:import", rfl⟩] }
#guard (consistency {}).answer == some true
#guard (consistency external).answer == none
#guard (entailment external {}).answer == none
#guard (entailment {} external).answer == none
#guard (entailment {} { axioms := [.classAssertion [] (.cls DS.nothing) (.anon "a")] }).answer == none

#print axioms consistency_sound
#print axioms entailment_sound
#print axioms transport
#print axioms transport_entailment
#print axioms consistency_context
#print axioms entailment_context

end L4Factoidal.OWL.StructuralCheck
