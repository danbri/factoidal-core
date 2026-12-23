/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.1 and 4.2.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The model contains lists but no onProperties edges. The optional
multiple-property rows are therefore satisfied at either setting.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedProperties
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedRestrictions
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF Spec2004 JointDatatypes

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (lit : WfLiteral → U (family o pair)) {P : Plain → Prop}
local notation "D" => rdf o iri tags r
local notation "N" => numbers o pair
local notation "J" => interp N lit

/-- Verification.
Says: one carrier meets all required tables, including the interpretation
conditions for collections and the chosen level of tuple support.
Does not say: this proves the informative comprehension principles. -/
theorem carrier (b : Basis D P J (realise o pair)) (multiple : Bool) :
    Carrier D P multiple J (b.parameters multiple) (realise o pair) where
  toGround := b.toGround
  values := b.realises multiple
  mode := EmptySequences.mode J multiple
  tables := {
    vocabulary := by
      change VocabularyTables J (EmptySequences.tuples J multiple).isSome
      rw [EmptySequences.mode]
      exact vocabulary N lit multiple
    boolean := boolean N lit
    restrictions := restrictions o pair iri tags r lit b
    multiple := fun _ _ => {
      someValues := fun _ _ _ _ _ _ _ on => (no_link lit _ _ on).elim
      allValues := fun _ _ _ _ _ _ _ on => (no_link lit _ _ on).elim
    }
    facets := fun _ _ _ _ _ base => (no_link lit _ _ base).elim
    relations := relations N lit
    properties := properties N lit
  }

/-- Witness.
Says: the verified carrier and the corresponding literal assignment
give an OWL interpretation at the stated map.
Does not say: the interpretation satisfies every graph. -/
theorem interpretation (b : Basis D P J (realise o pair)) (multiple : Bool) :
    Rdf2004.Interpretation D multiple (scope D P)
      (assignment (i := J) D (realise o pair)) (b.parameters multiple) (realise o pair) :=
  (carrier o pair iri tags r lit b multiple).complete

#print axioms carrier
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
