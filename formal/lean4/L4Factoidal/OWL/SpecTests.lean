/-
Mathematical examples that compile with the OWL specification alone.
No engine output, case manifest or evaluator is used as evidence.
-/
import L4Factoidal.OWL.Spec

namespace L4Factoidal.OWL.SpecTests

open Direct

private def universal (δ : Type) : Interp δ := ⟨fun _ _ => True, fun _ _ _ => True⟩

/-- Distinct names can denote the same object. Two assertions in the
axiom set need not witness two different successors. -/
theorem two_names_one_object :
    Satisfiable (fun a =>
      a = .propertyAssertion "p" "s" "x" ∨ a = .propertyAssertion "p" "s" "y" ∨
      a = .classAssertion "s" (.atMostQ 1 "p" (.atom "C"))) := by
  refine ⟨Unit, universal Unit, fun _ => (), ?_⟩
  rintro _ (rfl | rfl | rfl)
  · trivial
  · trivial
  · rintro ⟨_, inj, _⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 (Subsingleton.elim _ _))

/-- Conversely two names alone do not force identity or difference. -/
theorem open_identity :
    ¬ Entails (fun _ => False) (fun a => a = .same "x" "y") ∧
    ¬ Entails (fun _ => False) (fun a => a = .different "x" "y") := by
  constructor
  · intro h
    exact (by decide : "x" ≠ "y") (h String (universal String) id (by intro _ ha; contradiction) _ rfl)
  · intro h
    exact h Unit (universal Unit) (fun _ => ()) (by intro _ ha; contradiction) _ rfl rfl

theorem empty_qualifier :
    extension (universal Unit) (.atLeastQ 0 "p" .bot) () :=
  ⟨fun _ => (), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- An infinite interpretation can violate every finite upper bound. -/
theorem infinitely_many (n : Nat) :
    ¬ extension (universal Nat) (.atMostQ n "p" (.atLeast 1 "p")) 0 := by
  intro bound
  exact bound ⟨Fin.val, fun _ _ h => Fin.ext h, fun _ =>
    ⟨trivial, Fin.val, fun _ _ h => Fin.ext h, fun _ => trivial⟩⟩

open Struct.Imports

private def imports (i j : Nat) : Prop := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

theorem import_cycle (i : Nat) : Closure imports 0 i ↔ i = 0 ∨ i = 1 := by
  constructor
  · exact least (S := fun j => j = 0 ∨ j = 1) (.inl rfl)
      (by rintro _ _ _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp) i
  · rintro (rfl | rfl)
    · exact .self
    · exact .step .self (.inl ⟨rfl, rfl⟩)

theorem anonymous_scopes :
    ¬ Apart (fun (a x : String) => a = x) (fun (_ : Nat) a => a = "shared") := by
  intro apart
  exact (by decide : (0 : Nat) ≠ 1) (apart 0 1 "shared" "shared" "shared" rfl rfl rfl rfl)

private def source : Nat → Ontology
  | 0 => fun a => a = .same "x" "y"
  | _ + 1 => fun a => a = .different "x" "y"

/-- Each source admits a model on its own. No single interpretation of
the two names can satisfy the axioms in the cyclic import closure. -/
theorem incompatible_imports :
    (∀ o, Satisfiable (source o)) ∧ ¬ Satisfiable (withImports imports 0 source) := by
  constructor
  · intro o
    cases o with
    | zero =>
      refine ⟨Unit, universal Unit, fun _ => (), ?_⟩
      rintro _ rfl
      rfl
    | succ n =>
      refine ⟨String, universal String, id, ?_⟩
      rintro _ rfl
      exact (by decide : "x" ≠ "y")
  · rintro ⟨δ, I, σ, h⟩
    have allSources := (model_withImports_iff imports 0 source I σ).mp h
    have agree : σ "x" = σ "y" := allSources 0 .self (.same "x" "y") rfl
    exact allSources 1 ((import_cycle 1).mpr (.inr rfl)) (.different "x" "y") rfl agree

#print axioms incompatible_imports
#print axioms two_names_one_object
#print axioms open_identity
#print axioms infinitely_many
#print axioms import_cycle
#print axioms anonymous_scopes

end L4Factoidal.OWL.SpecTests
