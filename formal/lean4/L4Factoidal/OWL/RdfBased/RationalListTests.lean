/-
New-Feature-Rational-002, RDF/XML premise in third_party/testing/owl/all.rdf.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The published rdf:rest object is the RDF namespace IRI. The first
control concerns only the syntax of the asserted graph. In particular,
different IRIs may denote the same resource. The second control
substitutes rdf:nil and concerns only that hypothetical graph.
-/
import L4Factoidal.OWL.RdfBased.CardinalityInput
import L4Factoidal.OWL.RdfBased.EnumerationCheck
import L4Factoidal.OWL.RdfBased.MaximumLaws

namespace L4Factoidal.OWL.RdfBased.RationalListTests
open L4Factoidal.RDF Spec2004 RL CardinalityInput
open Struct.DL.DatatypeVocabulary (RealFamily)

private def rdfNamespace : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#",rfl⟩
private def dp : WfIri := ⟨"http://example.org/dp",rfl⟩
private def owner : Subject := .iri ⟨"http://example.org/a",rfl⟩
private def decimal : WfLiteral := ⟨⟨"0.5",xsdDecimal,none,none⟩,rfl⟩
private def rational : WfLiteral := ⟨⟨"1/2",DS.Numeric.rationalIRI,none,none⟩,rfl⟩
private def two : Term := .literal ⟨⟨"2",xsdNonNegativeInteger,none,none⟩,rfl⟩

def premise (last : WfIri) : List Triple :=
  [⟨.bnode "head",rdfFirst,.literal decimal⟩,
   ⟨.bnode "head",rdfRest,.bnode "tail"⟩,
   ⟨.bnode "tail",rdfFirst,.literal rational⟩,
   ⟨.bnode "tail",rdfRest,.iri last⟩,
   ⟨.bnode "range",owlOneOf,.bnode "head"⟩,
   ⟨.bnode "u",owlAllValuesFrom,.bnode "range"⟩,
   ⟨.bnode "u",owlOnProperty,.iri dp⟩,
   ⟨owner,rdfType,.bnode "u"⟩,
   ⟨.bnode "v",owlMinCardinality,two⟩,
   ⟨.bnode "v",owlOnProperty,.iri dp⟩,
   ⟨owner,rdfType,.bnode "v"⟩,
   ⟨.bnode "u",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "v",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "range",rdfType,.iri RDFS.rdfsDatatype⟩,
   ⟨.iri dp,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩]

theorem published_no_reading :
    ¬ ∃ es, RL.Collection (.ofList (premise rdfNamespace)) (.bnode "head") es := by
  rw [← EnumerationCheck.hasReading_iff]
  decide +kernel

theorem corrected_reading :
    RL.Collection (.ofList (premise rdfNil)) (.bnode "head")
      [.literal decimal,.literal rational] :=
  .cons (node := .bnode "head") (tail := .bnode "tail")
    (by rw [GraphDen.mem_ofList]; decide) (by rw [GraphDen.mem_ofList]; decide)
    (.cons (node := .bnode "tail") (tail := .iri rdfNil)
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
end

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
  let half := embed ((JointDatatypes.source o iri tag).real (DS.Numeric.RealValue.ofRat (mkRat 1 2)))
  have seq : SeqIs i (a "head") [half,half] := by
    refine ⟨a "tail",?_,link proj sat (s := .bnode "head") (q := rdfRest)
      (y := .bnode "tail") (by decide),i.iIri rdfNil,?_,link proj sat
      (s := .bnode "tail") (q := rdfRest) (y := .iri rdfNil) (by decide),rfl⟩
    · exact first sem cover sat (pg := pg) (s := .bnode "head") (w := decimal)
        (n := mkRat 1 2) (by rw [proj,GraphDen.mem_ofList]; decide) (by decide) (by decide +kernel)
    · exact first sem cover sat (pg := pg) (s := .bnode "tail") (w := rational)
        (n := mkRat 1 2) (by rw [proj,GraphDen.mem_ofList]; decide) (by decide) (by decide +kernel)
  have edge (s : Subject) (q : WfIri) (y : Subject)
      (hit : (⟨s,q,y.toTerm⟩ : Triple) ∈ premise rdfNil) := link proj sat (y := y) hit
  have members := ((sem.tables.boolean.oneOf _ _ _ seq).mp
    (edge (.bnode "range") owlOneOf (.bnode "head") (by decide))).2
  have values := (sem.tables.restrictions.allValues _ _ _
    (edge (.bnode "u") owlAllValuesFrom (.bnode "range") (by decide))
    (edge (.bnode "u") owlOnProperty (.iri dp) (by decide)) _).mp
      (edge owner rdfType (.bnode "u") (by decide))
  have bound := numeral proj sat sem cover (s := .bnode "v") (q := owlMinCardinality)
    (u := two) (n := 2) (by decide) (by decide +kernel)
  have many := (sem.tables.restrictions.cardinality .minimum _ 2 _ bound
    (edge (.bnode "v") owlOnProperty (.iri dp) (by decide)) _).mp
      (edge owner rdfType (.bnode "v") (by decide))
  refine (MaximumLaws.one_iff _).mpr ?_ many
  intro x y hx hy
  have left := (members x).mp (values x hx)
  have right := (members y).mp (values y hy)
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at left right
  exact left.trans right.symm

#print axioms published_no_reading
#print axioms corrected_reading
#print axioms corrected_inconsistent
end L4Factoidal.OWL.RdfBased.RationalListTests
