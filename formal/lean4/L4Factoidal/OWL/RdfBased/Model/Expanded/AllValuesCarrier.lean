/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4–4.5 and §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Combine the new vocabulary and list interpretation with the
supplied datatype meanings. The restriction predicates have no
defining links, including in the optional tuple interpretation.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValuesBasis
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValuesVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValuesTables

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
open L4Factoidal.RDF Spec2004

variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => interp lit

theorem restrictions (ns : NonnegativeValues J) : RestrictionTables J ns where
  someValues _ _ _ _ e := (no_link lit _ _ e).elim
  allValues _ _ _ _ e := (no_link lit _ _ e).elim
  hasValue _ _ _ _ e := (no_link lit _ _ e).elim
  hasSelf _ _ _ _ e := (no_link lit _ _ e).elim
  cardinality _ _ _ _ _ e := (no_link lit _ _ e).elim
  onClass _ _ _ _ _ _ e := (no_link lit _ _ e).elim
  onData _ _ _ _ _ _ e := (no_link lit _ _ e).elim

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

/-- A complete interpretation at the given basis, for either choice
of tuple support. The choice of all resources as literal values
belongs only to this model. -/
theorem interpretation (b : Basis D P J e) (multiple : Bool) :
    Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D e)
      (b.parameters multiple) e :=
  (carrier lit b multiple).complete

#print axioms restrictions
#print axioms carrier
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
