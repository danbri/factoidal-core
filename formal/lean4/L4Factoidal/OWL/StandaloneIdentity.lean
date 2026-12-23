/-
OWL 2 Structural Specification (2012), §§2.1, 3.4, 3.6 and 5.8.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Resolving more documents cannot supply missing declarations to a root
without imports. Structural identity suffices to transfer this fact
between written representatives.
-/
import L4Factoidal.OWL.DLImports

namespace L4Factoidal.OWL.Struct.DL.Family
open Structural Imports

variable {Id V : Type} {F : Family Id} {root : Id} {s : Source}
    {standard : DS.DatatypeMap V}

/-- Closure.
Says: without imports the root contributes the entire axiom set.
Does not say: the family contains only one document. -/
theorem axiomSet_of_standalone (none : ∀ i, ¬ (F.doc root).imports i) :
    F.axiomSet root = (F.doc root).axioms := by
  have only : ∀ o, Closure F.edge root o → root = o := by
    apply least (S := fun o => root = o) rfl
    rintro _ _ rfl ⟨i,imp,_⟩
    exact (none i imp).elim
  funext a
  apply propext
  constructor
  · rintro ⟨o,path,mem⟩
    exact (only o path).symm ▸ mem
  · exact fun mem => ⟨root,.self,mem⟩

/-- Structural invariance.
Says: a structurally equivalent standalone source presents all the
axiom identities of the root closure.
Does not say: the two written axiom sets are equal. -/
theorem identities_of_standalone (same : ontologyId (F.doc root) = ontologyId s)
    (none : ∀ i, ¬ s.imports i) : F.identities root = (ontologyId s).axioms := by
  have imports := ((ontologyId_eq_iff _ _).mp same).2.2.1
  rw [identities, axiomSet_of_standalone (fun i h => none i ((imports i).mp h))]
  exact congrArg OntologyDen.axioms same

/-- Typing criterion.
Says: §5.8.1 can be checked on any standalone representative of the root.
Does not say: checking an importer in isolation suffices. -/
theorem typing_of_standalone (same : ontologyId (F.doc root) = ontologyId s)
    (none : ∀ i, ¬ s.imports i) :
    Typing (F.identities root) ↔ Typing (ontologyId s).axioms := by
  rw [identities_of_standalone same none]

/-- Typing obstruction.
Says: a typing failure excludes every family with this standalone root identity.
Does not say: a different structural reading of a document also fails. -/
theorem no_conditions_of_typing (same : ontologyId (F.doc root) = ontologyId s)
    (none : ∀ i, ¬ s.imports i) (bad : ¬ Typing (ontologyId s).axioms) :
    ¬ F.Conditions standard root :=
  fun ok => bad ((typing_of_standalone same none).mp ok.atRoot.closure.typing)

/-- Multiplicity obstruction.
Says: once the written chain productions of the witness are valid,
an arity failure transfers to every equivalent root, even with imports.
Does not say: structural identity preserves explicit chain syntax. -/
theorem no_conditions_of_arity (same : ontologyId (F.doc root) = ontologyId s)
    (chains : ∀ a, s.axioms a → Arity.chainSyntax a) (bad : ¬ Arity.ontology s) :
    ¬ F.Conditions standard root := by
  intro ok
  have arity := ok.atRoot.source.arity
  exact bad ((Arity.ontology_congr ((Arity.ontology_iff _).mp arity).1 chains same).mp arity)

#print axioms axiomSet_of_standalone
#print axioms identities_of_standalone
#print axioms typing_of_standalone
#print axioms no_conditions_of_typing
#print axioms no_conditions_of_arity
end L4Factoidal.OWL.Struct.DL.Family
