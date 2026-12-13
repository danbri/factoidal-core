/-
OWL 2 Structural Specification §§3.4–3.5 and Direct Semantics §§2.3–2.5.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Import edges are already resolved, for example by Struct.Imports.Directly.
Each source supplies its set of logical axioms in the named object fragment.
Document retrieval and the translation from structural syntax are separate.
-/
import L4Factoidal.OWL.StructuralSpec
import L4Factoidal.OWL.DirectSpec

namespace L4Factoidal.OWL.Direct
open Struct.Imports

variable {Id : Type} (edge : Id → Id → Prop) (root : Id) (sources : Id → Ontology)

/-- This fragment has no occurrences of anonymous individuals. -/
private theorem apart : Apart (fun _ (_ : Empty) => False) sources :=
  fun _ _ _ _ x => nomatch x

/-- The logical axioms in the imports closure, including the root. -/
def withImports : Ontology :=
  axiomClosure edge root sources _ (apart sources)

/-- One interpretation of the vocabulary must satisfy all the sources
simultaneously, including when they refer to each other. -/
theorem model_withImports_iff {δ : Type} (I : Interp δ) (σ : Ind → δ) :
    Model I σ (withImports edge root sources) ↔
      ∀ o, Closure edge root o → Model I σ (sources o) :=
  axiomClosure_least (apart sources) (holds I σ)

theorem entails_import {o : Id} (reachable : Closure edge root o) :
    Entails (withImports edge root sources) (sources o) :=
  fun _ I σ h => (model_withImports_iff edge root sources I σ).mp h o reachable

#print axioms model_withImports_iff
#print axioms entails_import

end L4Factoidal.OWL.Direct
