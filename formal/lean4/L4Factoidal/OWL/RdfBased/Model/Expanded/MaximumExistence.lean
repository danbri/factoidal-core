/-
OWL 2 RDF-Based Semantics §§4–5. Combine the table proofs with the
joint datatype map at the requested RDF reading and tuple option.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumBasis
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumProperties
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRestrictions

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
open L4Factoidal.RDF Spec2004 JointDatatypes

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "N" => numbers o pair
local notation "J" => interp N lit

theorem laws (b : Basis D P J (realise o pair)) (multiple : Bool) : b.Laws multiple where
  empty := empty N lit
  vocabulary := vocabulary N lit multiple
  boolean := boolean N lit
  restrictions := restrictions o pair iri tags r lit P b
  atNil := atNil N lit
  relations := relations N lit
  properties := properties N lit

include accept plain in
theorem interpretation (multiple : Bool) :
    ∃ p, Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D (realise o pair))
      p (realise o pair) := by
  have b := basis o pair iri tags r accept lit P plain
  exact ⟨_,(b.carrier (laws o pair iri tags r lit P b multiple)).complete⟩

#print axioms laws
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
