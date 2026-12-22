/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.4 and Table 5.7.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Datatype-Float-Discrete-001, Approved in third_party/testing/owl/all.rdf.
The graph transcribes the normative RDF/XML document. This proof
concerns its RDF-Based reading. It tests the consequence of the
printed property guard of Table 5.7 independently of whether there
is a representable floating value between two bounds.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004
import L4Factoidal.OWL.RdfBased.FloatingFacetConsequences

namespace L4Factoidal.OWL.RdfBased.FloatingFacetTests
open L4Factoidal.RDF Spec2004 RL VocabularyTables

private def a : WfIri := ⟨"http://example.org/ontology/a",rfl⟩
private def dp : WfIri := ⟨"http://example.org/ontology/dp",rfl⟩
abbrev floatIRI := DS.Floating.Format.single.iri
private def lower : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#minExclusive",rfl⟩
private def upper : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#maxExclusive",rfl⟩

/-- The two links from the datatype restriction and the four triples
introduced by rdf:parseType="Collection". The two rdf:Description
elements contribute the objects of the rdf:first triples. -/
def restriction : Graph2004 := fun t =>
  t = ⟨.bnode "range",owlOnDatatype,.iri floatIRI⟩ ∨
  t = ⟨.bnode "range",owlWithRestrictions,.bnode "head"⟩ ∨
  t = ⟨.bnode "head",rdfFirst,.bnode "min"⟩ ∨
  t = ⟨.bnode "head",rdfRest,.bnode "tail"⟩ ∨
  t = ⟨.bnode "tail",rdfFirst,.bnode "max"⟩ ∨
  t = ⟨.bnode "tail",rdfRest,.iri rdfNil⟩

/-- The anonymous ontology header has its own blank node. The xml:base
is http://example.org/ontology/ for both the relative names. -/
def withoutFacets : Graph2004 := fun t =>
  restriction t ∨
  t = ⟨.bnode "ontology",rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri dp,rdfType,.iri owlDatatypeProperty⟩ ∨
  t = ⟨.iri a,rdfType,.bnode "some"⟩ ∨
  t = ⟨.bnode "some",rdfType,.iri owlRestriction⟩ ∨
  t = ⟨.bnode "some",owlOnProperty,.iri dp⟩ ∨
  t = ⟨.bnode "some",owlSomeValuesFrom,.bnode "range"⟩ ∨
  t = ⟨.bnode "range",rdfType,.iri rdfsDatatype⟩

def premise : Graph2004 := fun t =>
  withoutFacets t ∨
  t = ⟨.bnode "min",lower,.typed ⟨"0.0",floatIRI⟩⟩ ∨
  t = ⟨.bnode "max",upper,.typed ⟨"1.401298464324817e-45",floatIRI⟩⟩

/-- The control removes exactly the two explicit facet assertions.
Both list cells and their links survive. -/
theorem deletion : withoutFacets = fun t => premise t ∧ t.p ≠ lower ∧ t.p ≠ upper := by
  apply Graph2004.ext
  intro t
  constructor
  · intro keep
    refine ⟨.inl keep,?_⟩
    rcases keep with (rfl | rfl | rfl | rfl | rfl | rfl) |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rintro ⟨keep | rfl | rfl,lo,hi⟩
    · exact keep
    · exact (lo rfl).elim
    · exact (hi rfl).elim

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}

/-- A condition on interpretations at fixed datatype meanings and
tuple mode. It mentions no graph, lexical form or bound. -/
def ExcludesLists (D : Rdf2004.Specification A) (multiple : Bool) : Prop :=
  ∀ {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {embed : A → i.idom},
    Rdf2004.Interpretation D multiple v l p embed → ∀ {z s u : i.idom} {us : List i.idom},
    i.iext (i.iIri owlOnDatatype) z (i.iIri floatIRI) →
    i.iext (i.iIri owlWithRestrictions) z s →
    SeqIs i s (u :: us) → False

/-- A single assignment witnesses both the links of the restriction
and every edge of the sequence. No distinctness of the nodes is used. -/
theorem inconsistent (blocked : ExcludesLists D multiple) {g : Graph2004}
    (sub : restriction.Subset g) : ¬ Rdf2004.Consistent D multiple (· = g) := by
  intro consistent
  obtain ⟨v,i,l,p,embed,sem,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  obtain ⟨_,α,holds⟩ := sat.mono sub
  have base := (holds ⟨.bnode "range",owlOnDatatype,.iri floatIRI⟩ (.inl rfl)).2
  have decl := (holds ⟨.bnode "range",owlWithRestrictions,.bnode "head"⟩ (.inr (.inl rfl))).2
  have read : SeqIs i (α "head") [α "min",α "max"] := by
    refine ⟨α "tail",?_,?_,i.iIri rdfNil,?_,?_,rfl⟩
    · exact (holds ⟨.bnode "head",rdfFirst,.bnode "min"⟩ (.inr (.inr (.inl rfl)))).2
    · exact (holds ⟨.bnode "head",rdfRest,.bnode "tail"⟩
        (.inr (.inr (.inr (.inl rfl))))).2
    · exact (holds ⟨.bnode "tail",rdfFirst,.bnode "max"⟩
        (.inr (.inr (.inr (.inr (.inl rfl)))))).2
    · exact (holds ⟨.bnode "tail",rdfRest,.iri rdfNil⟩
        (.inr (.inr (.inr (.inr (.inr rfl)))))).2
  exact blocked sem base decl read

theorem premise_inconsistent (blocked : ExcludesLists D multiple) :
    ¬ Rdf2004.Consistent D multiple (· = premise) :=
  inconsistent blocked (fun _ h => .inl (.inl h))

theorem control_inconsistent (blocked : ExcludesLists D multiple) :
    ¬ Rdf2004.Consistent D multiple (· = withoutFacets) :=
  inconsistent blocked (fun _ h => .inl h)

/-! ## Instantiate the two relevant datatype meanings -/

variable {N : DS.DatatypeMap A} {e : DS.Floating.Format → DS.Floating.Value → A}
    {r : DS.Numeric.RealValue → A}
    (laws : DS.Floating.Agrees N e r)
    (meaning : D.ref.meaning floatIRI = DirectMap.meaning N floatIRI)
    (real : D.ref.meaning DS.Numeric.realIRI = DirectMap.meaning N DS.Numeric.realIRI)

include laws meaning real

theorem excludes (multiple : Bool) : ExcludesLists D multiple := by
  intro v i l p embed sem z s u us base decl read
  exact FloatingFacetConsequences.no_nonempty laws sem .single meaning real base decl read

/-- The catalogue premise is inconsistent under the supplied float
and real laws. Other datatype entries are unrestricted here. -/
theorem datatype_float_discrete_001 (multiple : Bool) :
    ¬ Rdf2004.Consistent D multiple (· = premise) :=
  premise_inconsistent (excludes laws meaning real multiple)

/-- Even without the two facet triples, Table 5.7 permits the top
object property to supply a real value at each sequence position.
No evaluation of the lexical forms or rounding is needed. -/
theorem without_explicit_facets (multiple : Bool) :
    ¬ Rdf2004.Consistent D multiple (· = withoutFacets) :=
  control_inconsistent (excludes laws meaning real multiple)

#print axioms deletion
#print axioms inconsistent
#print axioms premise_inconsistent
#print axioms control_inconsistent
#print axioms datatype_float_discrete_001
#print axioms without_explicit_facets
end L4Factoidal.OWL.RdfBased.FloatingFacetTests
