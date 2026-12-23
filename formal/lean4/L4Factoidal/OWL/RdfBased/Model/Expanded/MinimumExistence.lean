/-
Share the carrier between the universal-property and identity
witnesses. The restrictions require their own proofs for each
role. A list is present in both modes of the tuple conditions.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumProperties
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRestrictions
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumBasis

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "J" => interp n lit

open Spec2004

variable {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop} {e : A → U M}

theorem carrier (b : Basis D P J e) (multiple : Bool) (rows : RestrictionTables J b.numbers) :
    Carrier D P multiple J (b.parameters multiple) e where
  toGround := b.toGround
  values := b.realises multiple
  mode := EmptySequences.mode J multiple
  tables := {
    vocabulary := by
      change VocabularyTables J (EmptySequences.tuples J multiple).isSome
      rw [EmptySequences.mode]
      exact vocabulary n lit multiple
    boolean := boolean n lit
    restrictions := rows
    multiple := fun _ _ => {
      someValues := fun _ _ _ _ _ _ _ on => (no_link lit _ _ on).elim
      allValues := fun _ _ _ _ _ _ _ on => (no_link lit _ _ on).elim
    }
    facets := fun _ _ _ _ _ base => (no_link lit _ _ base).elim
    relations := relations n lit
    properties := properties n lit
  }

theorem interpretation (mode : n.layout = .minimum ∨ n.layout = .exactCount)
    (b : Basis D P J e) (multiple : Bool) :
    Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D e)
      (b.parameters multiple) e :=
  (carrier n lit b multiple (restrictions n lit mode b.numbers)).complete

#print axioms carrier
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
