/-
OWL 2 Structural Specification §11.2, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

The caller supplies a finite presentation of the axiom set being
checked. The §5.8.1 implicit built-in declarations are outside that set.
This decision is independent of other typing and global restrictions.
-/
import L4Factoidal.OWL.BodyOccurrences
import L4Factoidal.OWL.Structure
import L4Factoidal.OWL.DLImports

namespace L4Factoidal.OWL.TopDataCheck
open Struct Struct.Structural Struct.DL Struct.DL.Position

private theorem root_iff (h : ClassHead) :
    (¬ Entity.atClass .dataProperty DS.topData h) ↔ topDataRoot h := by
  cases h <;> simp [Entity.atClass, topDataRoot, ne_comm]

/-- The occurrence traversal and the condition on all class nodes
are dual. A forbidden occurrence has a finite path from the root.
In the other direction, the set of nodes with no such path is closed
under taking children. -/
theorem class_iff (c : ClassId) :
    (¬ Entity.inClass .dataProperty DS.topData c) ↔ InClass topDataRoot c := by
  constructor
  · intro noHit
    refine ⟨fun x => ¬ Entity.inClass .dataProperty DS.topData x, noHit, ?_⟩
    exact fun _ h => ⟨(root_iff _).mp fun atRoot => h (.here atRoot),
      fun _ edge hit => h (.child edge hit)⟩
  · rintro ⟨S, hc, closed⟩ hit
    induction hit with
    | here h => exact (root_iff _).mpr (closed _ hc).1 h
    | child edge _ ih => exact ih ((closed _ hc).2 _ edge)

private theorem named (i : RDF.WfIri) : InClass topDataRoot (classId (.cls i)) := by
  rw [inClass_iff]
  simp [classView, topDataRoot]

/-- Only SubDataPropertyOf has an exempt position. It has no class
expressions, so checking its subproperty suffices. In every other
axiom the §5.8 traversal counts exactly the forbidden positions. -/
private def allowed : Axiom → Bool
  | .subDataPropertyOf _ sub _ => sub != DS.topData
  | a => !(TypingCheck.body a).contains (.dataProperty, DS.topData)

private theorem allowed_iff (a : Axiom) :
    allowed a = true ↔ topDataAxiom (axiomId a) ∧
      EveryClass (InClass topDataRoot) (axiomId a) := by
  cases a with
  | declaration _ k _ =>
    cases k <;> simp [allowed, ← Bool.not_eq_true,
      TypingCheck.body_iff, axiomId, Entity.inBody, topDataAxiom, EveryClass, ne_comm]
  | _ =>
    simp [allowed, ← Bool.not_eq_true, TypingCheck.body_iff,
      axiomId, Entity.inBody, topDataAxiom, EveryClass, class_iff, named, ne_comm]
    all_goals exact and_comm

/-- Decide the owl:topDataProperty restriction for the supplied axioms.
This function does not resolve imports or insert declarations. -/
def check (o : Ontology) : Bool := o.axioms.all allowed

theorem check_iff (o : Ontology) :
    check o = true ↔ TopData (ontologyId o.written).axioms := by
  rw [check, List.all_eq_true]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩
    exact (allowed_iff a).mp (h a ha)
  · exact fun h a ha => (allowed_iff a).mpr (h _ ⟨a, ha, rfl⟩)

theorem check_congr {p q : Ontology}
    (same : (ontologyId p.written).axioms = (ontologyId q.written).axioms) :
    check p = check q := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff, same]

variable {Id V : Type} {F : Family Id} {root doc : Id} {standard : DS.DatatypeMap V}
    {o : Ontology}

theorem closure (same : (ontologyId o.written).axioms = F.identities root) :
    check o = true ↔ TopData (F.identities root) := by
  rw [check_iff, same]

theorem extension_failure (hit : check o = false)
    {ax : AxiomId → Prop} (sub : ∀ a, (ontologyId o.written).axioms a → ax a) :
    ¬ TopData ax := by
  intro valid
  have ok := (check_iff o).mpr (valid.subset sub)
  rw [hit] at ok
  contradiction

/-- Failure in any reachable source already excludes DL conformance,
even if the whole closure is not available as a finite enumeration. -/
theorem imports_failure (hit : check o = false) (source : F.doc doc = o.written)
    (reach : Imports.Closure F.edge root doc) : ¬ F.Conditions standard root := by
  intro valid
  refine extension_failure hit ?_ valid.atRoot.closure.global.topData
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ⟨doc, reach, by simpa only [source] using ha⟩, rfl⟩

#print axioms class_iff
#print axioms check_iff
#print axioms check_congr
#print axioms closure
#print axioms extension_failure
#print axioms imports_failure
end L4Factoidal.OWL.TopDataCheck
