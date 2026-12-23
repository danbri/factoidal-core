/-
OWL 2 RDF-Based Semantics §§4–5 (2012).
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A joint datatype interpretation with empty ontology class. RDF
and RDFS axioms, including container membership, hold unchanged.
The proof applies at either RDF reading and either tuple option.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.NoOntologyTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.Existence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.NoOntology
open L4Factoidal.RDF Spec2004 JointDatatypes

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "I" => model (family o pair) lit
local notation "J" => interp lit

/-- Model construction.
Says: satisfaction of RDF and RDFS vocabulary graphs of IRIs transfers.
Does not say: graph satisfaction transfers for arbitrary OWL terms. -/
private theorem axiom_rows (G : GraphDen)
    (over : ∀ {t}, t ∈ G → IriTripleOver (fun u => rdfVocabulary u ∨ rdfsVocabulary u) t)
    (h : GraphDen.Satisfies I G) : GraphDen.Satisfies J G := by
  obtain ⟨a,holds⟩ := h
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,hs,hp,hb⟩ := over mem
  change (J).iext (denote p) (denote s) (denote b)
  rw [fixed_rdf hs,fixed_rdf hp,fixed_rdf hb]
  exact holds _ mem

include accept plain in
/-- Model construction.
Says: the joint ground conditions survive the new ontology class denotation.
Does not say: arbitrary changes of RDF vocabulary preserve those conditions. -/
theorem ground : Ground D P J (realise o pair) := by
  have g := Expanded.ground o pair iri tags r accept lit P plain
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,g.plain,g.properties,
    axiom_rows o pair lit _ ?_ g.axioms,axiom_rows o pair lit _ ?_ g.schemaAxioms,
    g.member,g.faithful,?_,?_⟩
  · intro t mem
    obtain ⟨s,p,b,eq,hs,hp,hb⟩ := rdfAxioms_over mem
    exact ⟨s,p,b,eq,.inl hs,.inl hp,.inl hb⟩
  · intro t mem
    exact rdfsAxioms_over mem
  · intro u d hd
    have hu := ((source o iri tags).entry.mp hd).1
    exact (fixed_data (.inl ((standard o u).mp hu))).trans (g.named u d hd)
  · intro u d hd
    have hu := ((source o iri tags).entry.mp hd).1
    have eq : (J).iIri u = (I).iIri u := fixed_data (.inl ((standard o u).mp hu))
    rw [eq]
    exact g.datatype u d hd

include accept plain in
/-- Model construction.
Says: the interpretation provides a joint datatype basis.
Does not say: every joint basis has an empty ontology class. -/
theorem basis : Basis D P J (realise o pair) := by
  apply Standard.basis (S := source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground o pair iri tags r accept lit P plain)
  · intro u hu y
    have eq : (J).iIri u = (I).iIri u := fixed_data (.inl ((standard o u).mp hu))
    rw [eq]
    exact values o pair lit u hu y
  · apply Standard.separate (source o iri tags)
    intro f g hf hg e
    change denote (M := family o pair) f = denote g at e
    rw [fixed_data (.inr hf),fixed_data (.inr hg),name_facet hf,name_facet hg] at e
    exact U.facet.inj e

/-- Model construction.
Says: the model satisfies the remaining table requirements for either tuple option.
Does not say: these model choices are prescribed by OWL. -/
theorem laws (b : Basis D P J (realise o pair)) (multiple : Bool) : b.Laws multiple where
  empty := empty lit
  vocabulary := vocabulary lit multiple
  boolean := boolean lit
  restrictions := restrictions lit b.numbers
  atNil := atNil lit
  relations := relations lit
  properties := properties lit

include accept plain in
/-- Model construction.
Says: there exists a joint interpretation with empty owl:Ontology extension.
Does not say: this assignment satisfies any particular input graph. -/
theorem interpretation (multiple : Bool) :
    ∃ p, Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D (realise o pair))
      p (realise o pair) := by
  have b := basis o pair iri tags r accept lit P plain
  exact ⟨_,(b.carrier (laws o pair iri tags r lit P b multiple)).complete⟩

#print axioms axiom_rows
#print axioms ground
#print axioms basis
#print axioms laws
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.NoOntology
