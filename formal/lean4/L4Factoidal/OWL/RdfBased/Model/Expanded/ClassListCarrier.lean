/-
From a datatype basis to an interpretation with collections.
The collection interpretation imposes no condition of absence on
rdf:first. The optional tuple semantics is checked in both modes.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListRelations
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListExistence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

open Spec2004

theorem restrictions (ns : NonnegativeValues J) : RestrictionTables J ns where
  someValues _ _ _ _ e := (no_link lit _ _ e).elim
  allValues _ _ _ _ e := (no_link lit _ _ e).elim
  hasValue _ _ _ _ e := (no_link lit _ _ e).elim
  hasSelf _ _ _ _ e := (no_link lit _ _ e).elim
  cardinality b _ _ _ _ e := by cases b <;> exact (no_link lit _ _ e).elim
  onClass b _ _ _ _ _ e := by cases b <;> exact (no_link lit _ _ e).elim
  onData b _ _ _ _ _ e := by cases b <;> exact (no_link lit _ _ e).elim

variable {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop} {e : A → U M}

theorem carrier (b : Basis D P J e) (multiple : Bool) :
    Carrier D P multiple J (b.parameters multiple) e where
  toGround := b.toGround
  values := b.realises multiple
  mode := EmptySequences.mode J multiple
  tables := {
    vocabulary := by
      change VocabularyTables J (EmptySequences.tuples J multiple).isSome
      rw [EmptySequences.mode]
      exact vocabulary lit multiple
    boolean := boolean lit
    restrictions := restrictions lit b.numbers
    multiple := fun _ _ => {
      someValues := fun _ _ _ _ _ _ _ on => (no_link lit _ _ on).elim
      allValues := fun _ _ _ _ _ _ _ on => (no_link lit _ _ on).elim
    }
    facets := fun _ _ _ _ _ base => (no_link lit _ _ base).elim
    relations := relations lit
    properties := properties lit
  }

theorem interpretation (b : Basis D P J e) (multiple : Bool) :
    Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D e)
      (b.parameters multiple) e :=
  (carrier lit b multiple).complete

#print axioms restrictions
#print axioms carrier
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
