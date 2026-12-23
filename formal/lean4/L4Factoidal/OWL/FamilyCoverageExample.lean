/-
OWL 2 Structural Specification §§3.4 and 5.8.1. A declaration in an
importing ontology can cover a use in its axiom closure while leaving
that very use undeclared in the imported ontology's own closure.
-/
import L4Factoidal.OWL.FamilySyntax
import L4Factoidal.OWL.TypingCheck

namespace L4Factoidal.OWL.FamilyCoverageExample
open Struct Struct.Structural Struct.DL Struct.Imports L4Factoidal.RDF

inductive Doc where
  | importer | child

private def address : WfIri := ⟨"https://example.org/files/measurements.ofn",rfl⟩
private def measurements : WfIri := ⟨"https://example.org/measurements",rfl⟩
private def temperature : WfIri := ⟨"https://example.org/measurements#temperature",rfl⟩
private def reading : WfIri := ⟨"https://example.org/measurements#reading",rfl⟩

private def docs : Doc → Ontology
  | .importer => { iri := some ⟨"https://example.org/weather",rfl⟩, imports := [address],
                   axioms := [.declaration [] .dataProperty temperature] }
  | .child => { iri := some measurements, axioms := [.declaration [] .dataProperty reading,
                  .subDataPropertyOf [] temperature reading] }

def family : Family Doc where
  doc i := (docs i).written
  resolve i := if i = address then some .child else none
  apart := by
    intro i j a b x mem _ use
    cases i <;> simp [docs,Ontology.written] at mem
    · subst a; simp [uses,annotationsUse] at use
    · rcases mem with rfl | rfl <;> simp [uses,annotationsUse] at use

theorem loaded : Closure family.edge .importer .child :=
  .step .self ⟨address,List.mem_cons_self,by simp [family]⟩

/-- The access IRI need not be the ontology IRI. Both source
documents have all their declared imports resolved. -/
theorem resolved (d : Doc) (i : WfIri) (mem : (family.doc d).imports i) :
    family.resolve i = some .child ∧ (family.doc .child).iri ≠ some i := by
  cases d <;> simp [family,docs,Ontology.written] at mem
  subst i
  exact ⟨by simp [family],by decide⟩

private def combined : Ontology :=
  { axioms := (docs .importer).axioms ++ (docs .child).axioms }

private theorem combined_ids :
    (ontologyId combined.written).axioms = family.identities .importer := by
  apply congrArg (image axiomId)
  funext a
  apply propext
  change a ∈ (docs .importer).axioms ++ (docs .child).axioms ↔ family.axiomSet .importer a
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · exact ⟨.importer,.self,h⟩
    · exact ⟨.child,loaded,h⟩
  · rintro ⟨(_|_),_,h⟩
    · exact .inl h
    · exact .inr h

private theorem child_ids :
    (ontologyId (docs .child).written).axioms = family.identities .child := by
  have only : ∀ d, Closure family.edge .child d → d = .child := by
    apply least (S := fun d : Doc => d = .child) rfl
    rintro _ _ rfl ⟨i,mem,_⟩
    simp [family,docs,Ontology.written] at mem
  apply congrArg (image axiomId)
  funext a
  apply propext
  constructor
  · exact fun h => ⟨.child,.self,h⟩
  · rintro ⟨d,path,h⟩
    cases only d path
    exact h

theorem root_typed : Typing (family.identities .importer) :=
  (TypingCheck.closure (o := combined) combined_ids).typed.mp (by decide +kernel)

theorem child_compatible : CompatibleUses (family.identities .child) :=
  root_typed.compatible.subset (Family.identities_subset loaded)

/-- The subproperty occurs in the child. Only the superproperty
has an explicit declaration there. -/
theorem child_uncovered : ¬ Covered (family.identities .child) := by
  rw [← child_ids]
  intro covered
  have occ : Occurs (ontologyId (docs .child).written).axioms .dataProperty temperature :=
    ⟨_,⟨.subDataPropertyOf [] temperature reading,by simp [docs,Ontology.written],rfl⟩,
      rfl,.inl rfl⟩
  rcases covered _ _ (by decide) occ with builtin | ⟨_,a,mem,eq⟩
  · exact (by decide : ¬ Builtin .dataProperty temperature) builtin
  · simp [docs,Ontology.written] at mem
    rcases mem with rfl | rfl <;> simp [axiomId] at eq
    exact (by decide : reading ≠ temperature) eq.2

theorem child_untyped : ¬ Typing (family.identities .child) :=
  fun h => child_uncovered h.1

theorem excluded {V : Type} (D : DS.DatatypeMap V) : ¬ family.Conditions D .importer :=
  fun h => child_untyped (h.syntaxFacts.typing .child loaded)

#print axioms resolved
#print axioms root_typed
#print axioms child_compatible
#print axioms child_uncovered
#print axioms child_untyped
#print axioms excluded
end L4Factoidal.OWL.FamilyCoverageExample
