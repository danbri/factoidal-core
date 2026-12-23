/-
OWL 2 RDF-Based Semantics, Definitions 4.4–4.5 and §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The model admits both choices for tuple support. It contains rdf:first
and rdf:rest edges but has no nonempty sequence. This rules out the
optional rows on lists of properties, leaving the ordinary restriction
rows, including the universal restriction and every lower bound.
-/
import L4Factoidal.OWL.RdfBased.Model.Basis
import L4Factoidal.OWL.RdfBased.Model.Completion
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPairProperties
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPairRestrictions
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPairVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
open L4Factoidal.RDF Spec2004

variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
    {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop} {e : A → U M}

local notation "J" => interp n lit

/-- Soundness.
Says: this basis and the minimum layout realise the required parameters
and satisfy every semantic table for either choice of tuple support.
Does not say: a graph with an open collection determines these parameters. -/
theorem carrier (mode : n.layout = .minimum) (b : Basis D P J e) (multiple : Bool) :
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
    restrictions := restrictions n lit mode b.numbers
    multiple := fun _ _ => {
      someValues := fun _ _ _ _ read ne => (ne (only_nil n lit read).2).elim
      allValues := fun _ _ _ _ read ne => (ne (only_nil n lit read).2).elim
    }
    facets := fun _ _ _ _ _ base => (no_link lit _ _ base).elim
    relations := relations n lit
    properties := properties n lit
  }

/-- Soundness.
Says: the supplied datatype and RDF basis extends to an OWL 2
RDF-Based interpretation.
Does not say: a particular graph is true in that interpretation. -/
theorem interpretation (mode : n.layout = .minimum) (b : Basis D P J e) (multiple : Bool) :
    Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D e)
      (b.parameters multiple) e :=
  (carrier n lit mode b multiple).complete

#print axioms carrier
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
