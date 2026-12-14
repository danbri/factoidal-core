/-
OWL 2 Direct Semantics §§2.3.7–2.4. A family is first mapped one
document at a time. Only a complete, scoped family is eligible for
projection to the written axioms of its imports closure. This projection
is for logical checks only. It cannot stand in for a source in profile
or DL syntax checks.
-/
import L4Factoidal.OWL.MappingResolveCheck
import L4Factoidal.OWL.MappingInheritanceCheck

namespace L4Factoidal.OWL.Mapping.Resolve
open L4Factoidal.RDF Struct Struct.Structural

namespace Result
variable {r : Retrieval} {start : WfIri} (out : Result r start)

/-- An enumeration of the *logical input* expected by the existing
structural reasoner. Headers and source annotations stay in docs. -/
def logical : Ontology :=
  { axioms := out.keys.flatMap (fun i => (out.docs i).axioms) }

theorem logical_eq : out.logical.written.axioms = out.family.axiomSet out.root := by
  funext a
  apply propext
  change a ∈ out.keys.flatMap _ ↔ ∃ o, Imports.Closure out.family.edge out.root o ∧ _
  rw [List.mem_flatMap]
  exact exists_congr fun o => and_congr ((out.reachable o).trans out.linked.closure.symm) Iff.rfl

theorem logical_ids :
    images axiomId out.logical.axioms =
      out.index.axioms (fun o => (out.docs o).denote axiomId annotationId) out.root := by
  change image axiomId out.logical.written.axioms = _
  rw [logical_eq]
  exact out.linked.identities

end Result

namespace Direct

inductive Evidence where
  | existing (e : DirectCheck.Evidence)
  | inheritance

def Evidence.answer : Evidence → Option Bool
  | .existing e => e.answer
  | .inheritance => some true

def Evidence.description : Evidence → String
  | .existing e => e.description
  | .inheritance => "L4Factoidal.OWL.Mapping.Inheritance.check"

variable {V : Type} {D : DS.DatatypeMap V}

def Evidence.requires (D : DS.DatatypeMap V) : Evidence → Prop
  | .existing e => e.requires D
  | .inheritance => True

def consistency (p : Ontology) : Evidence := .existing (DirectCheck.consistency p)

def entailment (p q : Ontology) : Evidence :=
  let e := DirectCheck.entailment p q
  if e.answer.isNone && p.imports.isEmpty && q.imports.isEmpty &&
      Inheritance.check p.axioms q.axioms then .inheritance else .existing e

variable (v : DS.Vocabulary D) {b : Bool}

theorem entailment_sound {p q : Ontology} (scope : StructuralCheck.InScope v p)
    (laws : (entailment p q).requires D) (h : (entailment p q).answer = some b) :
    p.imports = [] ∧ q.imports = [] ∧
      (b = true ↔ DS.Entails v p.written.axioms q.written.axioms) := by
  unfold entailment at h laws
  dsimp only at h laws
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, List.isEmpty_iff] at ok
    cases h
    exact ⟨ok.1.1.2,ok.1.2,iff_of_true rfl (Inheritance.sound v ok.2)⟩
  · rename_i no
    rw [if_neg no] at laws
    exact DirectCheck.entailment_structure_sound v scope laws h

variable {r s : Retrieval} {start other : WfIri}

theorem family_consistency (p : Result r start) (scope : StructuralCheck.InScope v p.logical)
    (laws : (consistency p.logical).requires D) (h : (consistency p.logical).answer = some b) :
    b = true ↔ DS.Satisfiable v (p.family.axiomSet p.root) := by
  rw [← p.logical_eq]
  exact (DirectCheck.consistency_structure_sound v scope laws h).2

theorem family_entailment (p : Result r start) (q : Result s other)
    (scope : StructuralCheck.InScope v p.logical)
    (laws : (entailment p.logical q.logical).requires D)
    (h : (entailment p.logical q.logical).answer = some b) :
    b = true ↔ DS.Entails v (p.family.axiomSet p.root) (q.family.axiomSet q.root) := by
  rw [← p.logical_eq, ← q.logical_eq]
  exact (entailment_sound v scope laws h).2.2

#print axioms Result.logical_eq
#print axioms Result.logical_ids
#print axioms entailment_sound
#print axioms family_consistency
#print axioms family_entailment

end Direct
end L4Factoidal.OWL.Mapping.Resolve
