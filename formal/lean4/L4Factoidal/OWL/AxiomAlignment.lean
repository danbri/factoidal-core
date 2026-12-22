/-
Executable comparison of two already parsed OWL 2 (2012) documents.
The comparison concerns axiom sets only. Headers, ontology annotations,
the validity of the documents and each reader's fidelity are separate
questions. A failed comparison does not establish inequivalence.
-/
import L4Factoidal.OWL.DirectProjection
import L4Factoidal.OWL.StructuralAxiomComparison
import L4Factoidal.OWL.StructureEquivalenceRefinement

namespace L4Factoidal.OWL.AxiomAlignment
open Struct Struct.Structural

inductive Result where
  | sameAxioms
  | sameLogical
  | unresolvedImports
  | unproved
  deriving DecidableEq, Repr

def Result.accepts : Result → Bool
  | .sameAxioms | .sameLogical => true
  | _ => false

private def sameIds (xs ys : List Axiom) : Bool :=
  @decide _ (compareImages axiomId xs ys (fun x _ y => axiomDecision x y))

private theorem sameIds_iff (xs ys : List Axiom) :
    sameIds xs ys = true ↔ images axiomId xs = images axiomId ys :=
  @decide_eq_true_iff _ (compareImages axiomId xs ys (fun x _ y => axiomDecision x y))

private theorem logicalIds_list (o : Ontology) :
    DS.logicalIds o.written.axioms = images axiomId (o.axioms.filterMap DS.logicalPart) := by
  have h : DS.logicalAxioms o.written.axioms = members (o.axioms.filterMap DS.logicalPart) := by
    funext a
    simp [DS.logicalAxioms, Ontology.written, members, List.mem_filterMap]
  exact congrArg (image axiomId) h

def check (p q : Ontology) : Result :=
  if !p.imports.isEmpty || !q.imports.isEmpty then .unresolvedImports
  else if sameIds p.axioms q.axioms then .sameAxioms
  else if sameIds (p.axioms.filterMap DS.logicalPart) (q.axioms.filterMap DS.logicalPart)
    then .sameLogical
  else .unproved

variable {p q p' q' : Ontology}

theorem sameAxioms_iff :
    check p q = .sameAxioms ↔ p.imports = [] ∧ q.imports = [] ∧
      p.structural.axioms = q.structural.axioms := by
  change _ ↔ _ ∧ _ ∧ images axiomId p.axioms = images axiomId q.axioms
  simp [check, apply_ite (· = Result.sameAxioms), sameIds_iff, and_assoc]

theorem sameLogical_iff :
    check p q = .sameLogical ↔ p.imports = [] ∧ q.imports = [] ∧
      p.structural.axioms ≠ q.structural.axioms ∧
      DS.logicalIds p.written.axioms = DS.logicalIds q.written.axioms := by
  change _ ↔ _ ∧ _ ∧ images axiomId p.axioms ≠ images axiomId q.axioms ∧ _
  simp [check, apply_ite (· = Result.sameLogical), logicalIds_list, sameIds_iff, and_assoc]

theorem accepts_iff :
    (check p q).accepts = true ↔ p.imports = [] ∧ q.imports = [] ∧
      DS.logicalIds p.written.axioms = DS.logicalIds q.written.axioms := by
  have either : (check p q).accepts = true ↔
      check p q = .sameAxioms ∨ check p q = .sameLogical := by
    cases check p q <;> simp [Result.accepts]
  rw [either, sameAxioms_iff, sameLogical_iff]
  by_cases h : p.structural.axioms = q.structural.axioms
  · have eq : DS.logicalIds p.written.axioms = DS.logicalIds q.written.axioms :=
      DS.logicalIds_congr h
    simp [h, eq]
  · simp [h]

/-- The result depends only on whether there are imports and on the
two structural axiom sets. In particular the readers may enumerate them differently. -/
theorem check_congr (pi : p.imports.isEmpty = p'.imports.isEmpty)
    (qi : q.imports.isEmpty = q'.imports.isEmpty)
    (hp : p.structural.axioms = p'.structural.axioms)
    (hq : q.structural.axioms = q'.structural.axioms) :
    check p q = check p' q' := by
  classical
  have result (x y : Ontology) :
      check x y =
        (if !x.imports.isEmpty || !y.imports.isEmpty then .unresolvedImports
        else if image axiomId x.written.axioms = image axiomId y.written.axioms then .sameAxioms
        else if DS.logicalIds x.written.axioms = DS.logicalIds y.written.axioms then .sameLogical
        else .unproved) := by
    simp only [check, sameIds_iff, logicalIds_list]
    rfl
  change image axiomId p.written.axioms = image axiomId p'.written.axioms at hp
  change image axiomId q.written.axioms = image axiomId q'.written.axioms at hq
  rw [result p q, result p' q', DS.logicalIds_congr hp, DS.logicalIds_congr hq, hp, hq, pi, qi]

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

theorem equivalent (h : (check p q).accepts = true) :
    DS.Equivalent v p.written.axioms q.written.axioms :=
  DS.equivalent_of_logicalIds v (accepts_iff.mp h).2.2

theorem consistency (h : (check p q).accepts = true) :
    DS.Satisfiable v p.written.axioms ↔ DS.Satisfiable v q.written.axioms :=
  DS.equivalent_equisatisfiable v (equivalent v h)

theorem entailment (hp : (check p p').accepts = true) (hq : (check q q').accepts = true) :
    DS.Entails v p.written.axioms q.written.axioms ↔
      DS.Entails v p'.written.axioms q'.written.axioms := by
  have a := equivalent v hp
  have b := equivalent v hq
  exact ⟨fun h => DS.entails_trans v a.2 (DS.entails_trans v h b.1),
    fun h => DS.entails_trans v a.1 (DS.entails_trans v h b.2)⟩

#print axioms sameAxioms_iff
#print axioms sameLogical_iff
#print axioms accepts_iff
#print axioms check_congr
#print axioms consistency
#print axioms entailment
end L4Factoidal.OWL.AxiomAlignment
