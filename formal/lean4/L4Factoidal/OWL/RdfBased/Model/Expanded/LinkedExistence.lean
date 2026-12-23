/-
A model of OWL 2 RDF-Based Semantics §§4–5 at the joint datatype
map with an inhabited owl:onProperty. The linked interpretation
preserves all RDF and RDFS denotations and all datatype meanings
of the expanded interpretation. It gives a second existence proof
at the same parameters.
-/
import L4Factoidal.OWL.RdfBased.Model.BasisTransport
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.Existence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Linked
open L4Factoidal.RDF Spec2004 JointDatatypes

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "I" => model (family o pair) lit
local notation "J" => interp lit

/-- Reassign the five restriction names in any basis on these
resources. All datatype and facet names are fixed by the assignment.
The property, class and restriction tables are separate obligations. -/
theorem assign_basis (base : WfIri → U (family o pair))
    (b : Basis D P { I with iIri := base } (realise o pair)) :
    Basis D P { I with iIri := assign base } (realise o pair) := by
  apply Basis.reassign (assign base) (fun h => assign_rdf base h) b
  · intro u d hd
    exact assign_data base (.inl ((entry o iri tags r).mp hd).1)
  · intro u d hd f x active
    have hu := ((entry o iri tags r).mp hd).1
    obtain ⟨k,hk,agree⟩ := (D).standard u hu
    rw [hd] at hk
    cases hk
    exact assign_data base (.inr ((D).ref.facets u hu f x ((agree.2.2.1 f x).mp active)))

include accept plain in
theorem basis : Basis D P J (realise o pair) :=
  assign_basis o pair iri tags r lit P name (Expanded.basis o pair iri tags r accept lit P plain)

include accept plain in
theorem ground : Ground D P J (realise o pair) :=
  (basis o pair iri tags r accept lit P plain).toGround

theorem laws (b : Basis D P J (realise o pair)) (multiple : Bool) : b.Laws multiple where
  empty := empty lit
  vocabulary := vocabulary lit multiple
  boolean := boolean lit
  restrictions := restrictions lit b.numbers
  atNil := atNil lit
  relations := relations lit
  properties := properties lit

include accept plain in
theorem interpretation (multiple : Bool) :
    ∃ p, Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D (realise o pair))
      p (realise o pair) := by
  have b := basis o pair iri tags r accept lit P plain
  exact ⟨_,(b.carrier (laws o pair iri tags r lit P b multiple)).complete⟩

#print axioms assign_basis
#print axioms ground
#print axioms basis
#print axioms laws
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.Linked
