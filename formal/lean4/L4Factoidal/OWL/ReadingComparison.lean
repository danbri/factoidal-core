/-
Evidence for agreement or disagreement of two local OWL 2 (2012) readings.
Both documents are parsed. This client does not validate either parser.
A comparison never uses a task, expected answer or catalogue identifier.
-/
import L4Factoidal.OWL.ChainAlignment
import L4Factoidal.OWL.StringAxiomAlignment
import L4Factoidal.OWL.SeparationWitness

namespace L4Factoidal.OWL.ReadingComparison
open Struct

inductive Result where
  | sameAxioms | sameLogical | sameChain | sameStrings
  | countermodel | unresolvedImports | unproved
  deriving DecidableEq, Repr

def Result.answer : Result → Option Bool
  | .sameAxioms | .sameLogical | .sameChain | .sameStrings => some true
  | .countermodel => some false
  | _ => none

variable {V : Type} {D : DS.DatatypeMap V}

def Result.requires (D : DS.DatatypeMap V) : Result → Prop
  | .sameStrings => Nonempty (DS.Strings.Laws D)
  | _ => True

/-- Keep the weakest datatype requirement available. Test both
directions before leaving a mismatch open. -/
def check (p q : Ontology) : Result :=
  match AxiomAlignment.check p q with
  | .unresolvedImports => .unresolvedImports
  | .sameAxioms => .sameAxioms
  | .sameLogical => .sameLogical
  | .unproved =>
    if ChainAlignment.check p q then .sameChain
    else if SeparationWitness.check p.axioms q.axioms ||
        SeparationWitness.check q.axioms p.axioms then .countermodel
    else if StringAxiomAlignment.check p q then .sameStrings
    else .unproved

variable (v : DS.Vocabulary D) {p q : Ontology}

theorem sound {b : Bool} (laws : (check p q).requires D)
    (answer : (check p q).answer = some b) :
    p.imports = [] ∧ q.imports = [] ∧
      (b = true ↔ DS.Equivalent v p.written.axioms q.written.axioms) := by
  have closed : p.imports = [] ∧ q.imports = [] := by
    apply Classical.byContradiction
    intro bad
    have unresolved : AxiomAlignment.check p q = .unresolvedImports := by
      unfold AxiomAlignment.check
      by_cases hp : p.imports = []
      · have hq : q.imports ≠ [] := fun hq => bad ⟨hp,hq⟩
        simp [hq]
      · simp [hp]
    simp [check, unresolved, Result.answer] at answer
  refine ⟨closed.1, closed.2, ?_⟩
  unfold check at laws answer
  cases h : AxiomAlignment.check p q with
  | unresolvedImports => simp [h, Result.answer] at answer
  | sameAxioms | sameLogical =>
    simp [h, Result.answer] at answer
    subst b
    exact iff_of_true rfl (AxiomAlignment.equivalent v (by rw [h]; rfl))
  | unproved =>
    simp only [h] at laws answer
    split at answer
    · rename_i good
      cases answer
      exact iff_of_true rfl (ChainAlignment.equivalent v good)
    · rename_i miss
      split at answer
      · rename_i different
        cases answer
        refine iff_of_false (by decide) ?_
        intro eq
        rcases Bool.or_eq_true_iff.mp different with l | r
        · exact SeparationWitness.sound v l eq.1
        · exact SeparationWitness.sound v r eq.2
      · rename_i openPair
        split at answer
        · rename_i same
          cases answer
          simp only [if_neg miss, if_neg openPair, if_pos same, Result.requires] at laws
          obtain ⟨strings⟩ := laws
          exact iff_of_true rfl (StringAxiomAlignment.equivalent v strings same)
        · contradiction

#print axioms sound
end L4Factoidal.OWL.ReadingComparison
