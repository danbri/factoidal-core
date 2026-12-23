/-
OWL 2 RDF-Based Semantics (2012) §§4–5. A single interpretation
with nonempty collection and restriction links. The datatype map
and resource domain are shared. No empty-list assumption is used.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedListTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedExistence
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListExistence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedList
open L4Factoidal.RDF Spec2004 JointDatatypes

theorem basis (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules) :
    Basis (rdf o iri tags r) P (interp lit) (realise o pair) :=
  Linked.assign_basis o pair iri tags r lit P ClassList.denote
    (ClassList.basis o pair iri tags r accept lit P plain)

variable {M : Family} {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop}
    {e : A → U M} (lit : WfLiteral → U M)
local notation "J" => interp lit

/-- Model construction.
Says: A basis on this interpretation completes to a model in either
tuple mode. The singular owl:onProperty has an edge. The plural
owl:onProperties and owl:onDatatype have empty extensions here.
Does not say: these extensions are prescribed by the specification. -/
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

#print axioms basis
#print axioms carrier
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedList
