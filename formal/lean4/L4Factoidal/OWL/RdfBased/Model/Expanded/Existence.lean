/-
Model existence for OWL 2 RDF-Based Semantics §§4–5 (2012), relative
to the external lexical parameters of JointDatatypes. No surrogate
datatype meanings are used. The RDF 2004 interpretation uses its own
literal assignment as required by the specification. Neither a parser
nor a replay procedure is involved in this construction.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Values
import L4Factoidal.OWL.RdfBased.Model.Expanded.Schema
import L4Factoidal.OWL.RdfBased.Model.Expanded.Vocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.Relations
import L4Factoidal.OWL.RdfBased.Model.Expanded.Properties
import L4Factoidal.OWL.RdfBased.Model.Names

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF Spec2004 JointDatatypes

/-- The IRI syntax must admit the vocabulary required by OWL, RDF and
RDFS, including all container membership properties. -/
def IncludesVocabulary (iri : WfIri → Prop) := ∀ u, Toy.vocab.iri u → iri u

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "I" => model (family o pair) lit

include accept in
private theorem admitted (u : WfIri) (hu : Toy.vocab.iri u) :
    (D).syntaxRules.Reference u :=
  ⟨(Toy.reference tags u hu).1,accept u hu⟩

include accept plain in
theorem ground : Ground D P I (realise o pair) where
  names := (Names.required_iff _).mpr fun u hu => admitted o iri tags r accept u (.inr (.inr hu))
  rdfNames := fun u hu => admitted o iri tags r accept u (Toy.rdfNames u hu)
  schemaNames := fun u hu => admitted o iri tags r accept u (Toy.schemaNames u hu)
  expanded := by
    intro u d hd
    have h := ((source o iri tags).entry.mp hd).1
    exact admitted o iri tags r accept u (Toy.datatypeNames_in u ((standard o u).mp h))
  plainSyntax := plain
  plain := by
    intro a _
    apply (classOf lit 2 _).mpr
    change Mem (ext 2) 46
    unfold Mem; decide +kernel
  properties := fun q _ _ h => (classOf lit 1 q).mpr (edge_ip lit h)
  axioms := rdf_rows lit
  schemaAxioms := rdfs_rows lit
  member := container lit
  faithful := fun x y _ _ => injective o pair x y
  named := by
    intro u d hd
    obtain ⟨hu,rfl⟩ := (source o iri tags).entry.mp hd
    exact name_datatype ((standard o u).mp hu)
  datatype := by
    intro u d hd
    exact (vocabulary lit false).datatypes u
      ((standard o u).mp ((source o iri tags).entry.mp hd).1)

include accept plain in
theorem basis : Basis D P I (realise o pair) :=
  Standard.basis (S := source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground o pair iri tags r accept lit P plain) (values o pair lit)
    (facet_coherence o pair lit iri tags)

theorem laws (b : Basis D P I (realise o pair)) (multiple : Bool) : b.Laws multiple where
  empty := no_first lit
  vocabulary := vocabulary lit multiple
  boolean := boolean lit
  restrictions := restrictions lit b.numbers
  atNil := atNil lit
  relations := relations lit
  properties := property_tables lit

include accept plain in
/-- A model for arbitrary valid plain literals, all legal lexical forms
at the 33 datatype names, and either multiple-property option. -/
theorem interpretation (multiple : Bool) :
    ∃ p, Rdf2004.Interpretation D multiple (scope D P) (assignment (i := I) D (realise o pair))
      p (realise o pair) := by
  have b := basis o pair iri tags r accept lit P plain
  exact ⟨_,(b.carrier (laws o pair iri tags r lit P b multiple)).complete⟩

include pair accept in
theorem consistent (multiple : Bool) : Rdf2004.Consistent D multiple (fun _ => False) := by
  obtain ⟨p,h⟩ := interpretation o pair iri tags r accept (fun _ => nil)
    (fun _ => False) (fun _ h => h.elim) multiple
  exact ⟨_,_,_,p,_,h,fun _ h => h.elim⟩

#print axioms ground
#print axioms basis
#print axioms laws
#print axioms interpretation
#print axioms consistent
end L4Factoidal.OWL.RdfBased.Model.Expanded
