/-
WebOnt-description-logic-909, OWL 2 Structural Specification §§3, 5 and 11.
The object here is the written structural premise of NominalWitnessTests.
The separate XML replay compares the mapping result with its axiom set.
-/
import L4Factoidal.OWL.NominalDL
import L4Factoidal.OWL.NominalWitnessTests
import L4Factoidal.OWL.StructuralAxiomComparison

namespace L4Factoidal.OWL.NominalWitness.Tests
open L4Factoidal.RDF Struct Structural DL

/-- One source, no imports and no annotations. -/
def family := NominalDL.family premise

theorem no_imports (u : WfIri) : ¬ (family.doc ()).imports u := id

theorem axiom_closure : family.axiomSet () = (fun a => a ∈ premise) :=
  NominalDL.closure premise

theorem compatible : family.Compatible () := by
  rintro _ _ _ _ (⟨_,h,_⟩ | ⟨_,_,_,h,_⟩)
  · cases h
  · exact h

private theorem checked : NominalDL.check premise = true := by decide +kernel

theorem closure_conditions : ClosureConditions (family.identities ()) :=
  NominalDL.closure_conditions checked

private def different : List Axiom → Bool
  | [] => true
  | a :: as => as.all (fun b => !sameAxiom a b) && different as

theorem count : premise.length = 38 := rfl

-- Distinctness under §2.1 is an executable regression control. The
-- validity and model theorems use set membership independently.
#guard different premise

variable {V : Type} {D : DS.DatatypeMap V}

theorem dl_conditions (names : D.names = StandardDatatype) : family.Conditions D () :=
  NominalDL.conditions D names checked

theorem dl_scope (names : D.names = StandardDatatype) :
    ∀ a ∈ premise, DS.Scope.axiom (allNames D) a := by
  have ok := (dl_conditions names).scope
  rw [axiom_closure] at ok
  exact ok

/-- The singleton model satisfies the structural identities of the
closure, with the same vocabulary that witnesses logical scope. -/
theorem dl_model (names : D.names = StandardDatatype) :
    family.Conditions D () ∧
      ∃ (Obj Data : Type) (I : DS.Interpretation (allNames D) Obj Data),
        I.modelIds (family.identities ()) ∧ Subsingleton Obj := by
  obtain ⟨Obj,Data,I,m⟩ := consistent (allNames D)
  refine ⟨dl_conditions names,Obj,Data,I,?_,singleton (allNames D) I m⟩
  unfold Family.identities
  rw [axiom_closure]
  exact (I.modelIds_image _).mpr m

/-- The named individual d occurs in a class assertion. No explicit
declaration was supplied. §5.8.1 exempts named individuals, while
the optional §5.8.2 condition fails on this very ontology. -/
theorem optional_declarations : ¬ ConsistentDeclarations (family.identities ()) := by
  let d : WfIri := ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent909#d",rfl⟩
  have written : Axiom.classAssertion [] (.cls DS.thing) (.named d) ∈ premise := by
    apply List.mem_append_right
    exact List.mem_cons_self
  intro all
  apply NominalDL.undeclared checked d
  apply all
  unfold Family.identities
  rw [axiom_closure]
  exact ⟨_,⟨_,written,rfl⟩,.inr ⟨rfl,rfl⟩⟩

-- Positive and negative controls for the sufficient criterion.
#guard NominalDL.check (premise.reverse ++ premise)
#guard !NominalDL.check [.equivalentClasses [] [.cls DS.thing,.cls DS.thing]]
#guard !NominalDL.check [.classAssertion [] (.cls finite) sole]
#guard !NominalDL.check (.objectPropertyCharacteristic [] .transitive f :: premise)

#print axioms count
#print axioms closure_conditions
#print axioms axiom_closure
#print axioms dl_conditions
#print axioms dl_scope
#print axioms dl_model
#print axioms optional_declarations
end L4Factoidal.OWL.NominalWitness.Tests
