/-
New-Feature-Rational-002, RDF/XML premise in third_party/testing/owl/all.rdf.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The published rdf:rest object is the RDF namespace IRI. IRI inequality
alone would allow it to denote rdf:nil. The two restrictions and
numeric equality force semantic inequality in every model. Replacing
the IRI with rdf:nil therefore produces an inconsistent graph.
-/
import L4Factoidal.OWL.RdfBased.CardinalityInput
import L4Factoidal.OWL.RdfBased.EnumerationCheck
import L4Factoidal.OWL.RdfBased.EnumerationMinimum
import L4Factoidal.OWL.RdfBased.RationalPremises

namespace L4Factoidal.OWL.RdfBased.RationalListTests
open L4Factoidal.RDF Spec2004 RL CardinalityInput
open Struct.DL.DatatypeVocabulary (RealFamily)

open RationalPremises (dp owner two terminator)

private def decimal := RationalPremises.left .half
private def rational := RationalPremises.right .half

def premise (last : WfIri) : List Triple := RationalPremises.premise .half last

theorem published_no_reading :
    ¬ ∃ es, RL.Collection (.ofList (premise terminator)) (.bnode "b3") es := by
  rw [← EnumerationCheck.hasReading_iff]
  decide +kernel

theorem corrected_reading :
    RL.Collection (.ofList (premise rdfNil)) (.bnode "b3")
      [.literal decimal,.literal rational] :=
  .cons (node := .bnode "b3") (tail := .bnode "b4")
    (by rw [GraphDen.mem_ofList]; decide) (by rw [GraphDen.mem_ofList]; decide)
    (.cons (node := .bnode "b4") (tail := .iri rdfNil)
      (by rw [GraphDen.mem_ofList]; decide) (by rw [GraphDen.mem_ofList]; decide) .nil)

section
variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {i : RDF.Interp} {r : Reading} {multiple : Bool} {p : Parameters i}
    {embed : JointDatatypes.Domain o → i.idom} {g : Graph2004} {pg : g.Projectable}
    {l : Assignment i} {a : BnodeAssignment i.idom} {v : Vocabulary}

/-- Read a list element using the shared numeric domain. -/
private theorem first
    (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (cover : v.Covers g) (sat : ∀ t, g t → Holds l a t)
    {s : Subject} {w : WfLiteral} {n : Rat}
    (hit : (⟨s,rdfFirst,.literal w⟩ : Triple) ∈ g.project pg)
    (family : RealFamily w.val.datatype.val)
    (ok : DS.Numeric.readLexical w.val.datatype w.val.lexicalForm = some n) :
    i.iext (i.iIri rdfFirst) (denotSubject i a s)
      (embed ((JointDatatypes.source o iri tag).real (DS.Numeric.RealValue.ofRat n))) := by
  obtain ⟨⟨s',q,obj⟩,ht,eq⟩ := Graph2004.mem_project_iff.mp hit
  obtain ⟨es,ep,eo⟩ := Triple.mk.inj eq
  change q = rdfFirst at ep
  subst s q
  rcases obj with _ | _ | ⟨_,_ | _⟩ | t
  · contradiction
  · contradiction
  · cases eo
    exact ((by decide : ¬ RealFamily xsdString.val) family).elim
  · cases eo
    exact ((by decide : ¬ RealFamily rdfLangString.val) family).elim
  · cases eo
    let S := JointDatatypes.source o iri tag
    have name := S.numeric.name (dt := t.datatype) family
    have entry := S.entry.mpr ⟨name,rfl⟩
    have val : S.data.lexical (S.code t.datatype) t.text =
        some (S.real (DS.Numeric.RealValue.ofRat n)) := by
      change DS.Numeric.readLexical t.datatype t.text = some n at ok
      rw [DS.Numeric.readLexical_eq] at ok
      rw [S.lexical name,(S.numeric.agreement _ name family).2.1]
      simp only [DS.Numeric.fragment,ok,Option.map_some]
    rw [← sem.rdf.valid t (cover _ ht).2.2 _ ⟨_,sem.rdf.denotes entry,val⟩]
    exact (sat _ ht).2

/-- Necessity.
Says: in every model of the 002 graph, the asserted final rest
object must denote a different resource from rdf:nil.
Does not say: distinct IRIs generally have distinct denotations. -/
theorem final_distinct {last : WfIri} (proj : g.project pg = .ofList (premise last))
    (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (cover : v.Covers g) (sat : ∀ t, g t → Holds l a t) :
    i.iIri last ≠ i.iIri rdfNil := by
  have edge (s : Subject) (q : WfIri) (y : Subject)
      (hit : (⟨s,q,y.toTerm⟩ : Triple) ∈ premise last) := link proj sat (y := y) hit
  have bound := numeral proj sat sem cover (s := .bnode "b5") (q := owlMinCardinality)
    (u := two) (n := 2) (by simp [premise,RationalPremises.premise]) (by decide +kernel)
  have need : EnumerationMinimum.Required i (a "b3") 2 := by
    refine EnumerationMinimum.required sem.tables
      (edge (.bnode "b2") owlOneOf (.bnode "b3") ?_)
      (edge (.bnode "b1") owlAllValuesFrom (.bnode "b2") ?_)
      (edge (.bnode "b1") owlOnProperty (.iri dp) ?_)
      (edge owner rdfType (.bnode "b1") ?_) bound
      (edge (.bnode "b5") owlOnProperty (.iri dp) ?_)
      (edge owner rdfType (.bnode "b5") ?_)
    all_goals simp [premise,RationalPremises.premise,Subject.toTerm]
  refine EnumerationMinimum.not_nil need
    (first sem cover sat (pg := pg) (s := .bnode "b3") (w := decimal) (n := mkRat 1 2)
      ?_ (by decide) (by decide +kernel))
    (edge (.bnode "b3") rdfRest (.bnode "b4") ?_)
    (first sem cover sat (pg := pg) (s := .bnode "b4") (w := rational) (n := mkRat 1 2)
      ?_ (by decide) (by decide +kernel))
    (edge (.bnode "b4") rdfRest (.iri last) ?_)
  all_goals simp [proj,GraphDen.mem_ofList,premise,RationalPremises.premise,decimal,rational,
    Subject.toTerm]
end

/-- Consequence.
Says: every preimage of the original 002 graph entails the ground
owl:differentFrom statement, including coverage of all three names.
Does not say: the catalogue requests this extra entailment. -/
theorem different_from (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {g : Graph2004} {pg : g.Projectable}
    (proj : g.project pg = .ofList (premise terminator)) :
    Rdf2004.Entails (JointDatatypes.rdf o iri tag r) multiple (· = g)
      (· = Graph2004.singleton ⟨.iri terminator,owlDifferentFrom,.iri rdfNil⟩) := by
  rintro v i l p embed sem sat _ rfl
  obtain ⟨cover,a,holds⟩ := sat g rfl
  have edge := (sem.tables.relations.differentFrom _ _).mpr (final_distinct proj sem cover holds)
  have name : v.iri terminator := by
    have hit : (⟨.bnode "b4",rdfRest,.iri terminator⟩ : Triple) ∈ g.project pg := by
      rw [proj,GraphDen.mem_ofList]
      decide
    obtain ⟨⟨s,q,obj⟩,ht,eq⟩ := Graph2004.mem_project_iff.mp hit
    have same := (Triple.mk.inj eq).2.2
    rcases obj with _ | _ | ⟨_,_ | _⟩ | t <;> try contradiction
    cases same
    exact (cover _ ht).2.2
  refine ⟨?_,a,?_⟩
  · rintro _ rfl
    exact ⟨name,sem.names.1 owlDifferentFrom (by unfold Names.owl; decide +kernel),
      sem.rdf.names rdfNil (.inl (by decide))⟩
  · rintro _ rfl
    exact ⟨sem.rdf.properties _ _ _ edge,edge⟩

/-- Only the hypothetical rdf:nil variant is refuted. The two
distinct RDF literals denote one value. The minimum requires two. -/
theorem corrected_inconsistent (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList (premise rdfNil)) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList (premise rdfNil) →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  refine ⟨AliasProjection.exists_compatible (by decide +kernel),?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  exact final_distinct proj sem cover sat rfl

#print axioms final_distinct
#print axioms different_from
#print axioms published_no_reading
#print axioms corrected_reading
#print axioms corrected_inconsistent
end L4Factoidal.OWL.RdfBased.RationalListTests
