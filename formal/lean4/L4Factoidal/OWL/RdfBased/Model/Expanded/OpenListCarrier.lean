/-
Complete the interpretation with inhabited rdf:first and rdf:rest
extensions and no nonempty semantic sequence. The choice of tuple
support is independent of this use of the RDF collection vocabulary.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenListTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenListExistence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList
open L4Factoidal.RDF Spec2004

variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => interp lit

/-- This model leaves owl:onProperty empty. The cardinality rows
range over every number given by the datatype interpretation. -/
theorem restrictions (ns : NonnegativeValues J) : RestrictionTables J ns where
  someValues _ _ _ _ e := (no_link lit _ _ e).elim
  allValues _ _ _ _ e := (no_link lit _ _ e).elim
  hasValue _ _ _ _ e := (no_link lit _ _ e).elim
  hasSelf _ _ _ _ e := (no_link lit _ _ e).elim
  cardinality b _ _ _ _ e := by cases b <;> exact (no_link lit _ _ e).elim
  onClass b _ _ _ _ _ e := by cases b <;> exact (no_link lit _ _ e).elim
  onData b _ _ _ _ _ e := by cases b <;> exact (no_link lit _ _ e).elim

/-- The optional rows require a nonempty reading. This holds
for every tuple extension, without assuming the first relation empty. -/
theorem onProperties (t : RestrictionTables.TupleExtension J) :
    RestrictionTables.OnProperties J t where
  someValues _ _ _ _ read ne := (ne (only_nil lit read).2).elim
  allValues _ _ _ _ read ne := (ne (only_nil lit read).2).elim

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
    multiple := fun t _ => onProperties lit t
    facets := fun _ _ _ _ _ base => (no_link lit _ _ base).elim
    relations := relations lit
    properties := propertyTables lit
  }

theorem interpretation (b : Basis D P J e) (multiple : Bool) :
    Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D e)
      (b.parameters multiple) e :=
  (carrier lit b multiple).complete

#print axioms restrictions
#print axioms onProperties
#print axioms carrier
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList
