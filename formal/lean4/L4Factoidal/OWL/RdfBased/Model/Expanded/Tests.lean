/-
Controls for the RDF-Based joint model. The first tests exercise the
actual extensions, including a pair of disjoint datatypes that share a
sample colour. The last two are kernel-checked resource graph results.
-/
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.FirstOmissionLiteralTests

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck JointDatatypes DS
variable {o : Options} (pair : XmlPair o) (tags : String → Prop) (r : Reading) (multiple : Bool)

include pair in
theorem empty_document :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tags r) multiple (fun _ => False) :=
  consistent o pair _ tags r AliasJoint.vocabulary multiple

/-- The auxiliary property has one pair. The default interpretation
still assigns owl:onProperty the empty extension. -/
theorem restriction_control {M : Expanded.Family} (lit : WfLiteral → U M) (x y : U M) :
    ((model M lit).iext (prop 15) x y ↔ x = cls 4 ∧ y = prop 13) ∧
      ¬ (model M lit).iext ((model M lit).iIri owlOnProperty) x y :=
  ⟨(prop_edge lit 15 x y).trans (restriction_link x y),no_link lit x y⟩

/-- Both classes have colour 41. The actual values carry a binary
format tag even when the sequences of bytes are identical. -/
theorem binary_disjoint :
    edge (M := family o pair) 8 (name Binary.Format.hex.iri) (name Binary.Format.base64.iri) := by
  have hx := (binary o).name Binary.Format.hex
  have hy := (binary o).name Binary.Format.base64
  rw [disC_edge,name_datatype ((standard o _).mp hx),name_datatype ((standard o _).mp hy)]
  refine ⟨(member_ic _).mpr (.inr ⟨_,rfl⟩),(member_ic _).mpr (.inr ⟨_,rfl⟩),?_⟩
  rintro z ⟨a,rfl,ha⟩ ⟨b,eq,hb⟩
  cases U.value.inj eq
  obtain ⟨x,ex⟩ := ((binary o).space .hex a).mp (ha hx)
  obtain ⟨y,ey⟩ := ((binary o).space .base64 a).mp (hb hy)
  cases (binary o).injective (ex.trans ey.symm)

theorem distinct_facets {f g : WfIri} (ne : f ≠ g) :
    ¬ edge (M := family o pair) 5 (.facet f) (.facet g) := by
  intro h
  exact ne (U.facet.inj ((eqP_edge _ _).mp h).2)

/-- Each facet omits a source outside the induced sample. -/
theorem strict_subproperty (f : WfIri) :
    edge (M := family o pair) 3 (.facet f) (prop 14) ∧
    ¬ edge (M := family o pair) 3 (prop 14) (.facet f) := by
  rw [subP_edge,subP_edge]
  exact ⟨⟨(sub_data 14).mpr (.inr (.inr (.inr rfl))),fun _ _ => .inl rfl⟩,fun h => by
    rcases h.2 rfl rfl with e | e <;> contradiction⟩

private def x : WfIri := ⟨"urn:ex:x",rfl⟩
private def c : Triple := ⟨.iri x,rdfType,.iri owlClass⟩
private def goal : List Triple := [⟨.bnode "head",rdfFirst,.iri x⟩]

#guard AliasJoint.check [c]
#guard AliasJoint.counter [c,c] goal
#guard !AliasJoint.counter [c] [c]
#guard !AliasJoint.counter [c] []
#guard !AliasJoint.check goal
#guard !AliasJoint.check [⟨.iri rdfFirst,rdfType,.iri RDFS.rdfProperty⟩]
#guard !AliasJoint.check [⟨.iri owlThing,rdfType,.iri owlNothing⟩]
#guard !AliasJoint.check [⟨.iri ⟨"urn:with space",rfl⟩,rdfType,.iri owlClass⟩]

/-! ## Declarations in the expanded interpretation and projected goals -/

private def header : Triple := ⟨.bnode "z",rdfType,.iri VocabularyTables.owlOntology⟩
private def individual : Triple := ⟨.iri x,rdfType,.iri VocabularyTables.owlNamedIndividual⟩
private def typedGoal : List Triple :=
  goal ++ [⟨.bnode "head",owlMaxCardinality,
    .literal ⟨⟨"0",xsdIntIri,none,none⟩,by decide⟩⟩]

#guard AliasJoint.check [header,individual,c]
#guard AliasJoint.check [c,header,c,individual,header]
#guard AliasJoint.check [header,⟨.bnode "z",owlDisjointWith,.iri owlThing⟩]
#guard !AliasJoint.check [header,⟨.iri owlThing,owlDisjointWith,.iri owlThing⟩]
#guard !AliasJoint.check [⟨.iri rdfFirst,rdfType,.iri VocabularyTables.owlOntology⟩]
#guard !AliasJoint.check [⟨.iri ⟨"urn:with space",rfl⟩,rdfType,.iri VocabularyTables.owlNamedIndividual⟩]
#guard AliasJoint.projectedCounter [header] typedGoal
#guard !AliasJoint.counter [header] typedGoal
#guard !AliasJoint.projectedCounter [header] (goal ++ [⟨.bnode "a",rdfType,.literal (Literal.string "x")⟩])
#guard !AliasJoint.projectedCounter [header] (typedGoal.drop 1)
#guard AliasProjection.language "en-gb"
#guard !AliasProjection.language "en-"

include pair in
theorem header_witness : Rdf2004.Consistent (rdf o AliasJoint.admitted tags r) multiple
    (· = graph2004 [header,individual] (by decide)) :=
  AliasJoint.consistent pair tags r multiple (xs := [header,individual]) (by decide) (by decide +kernel)

include pair in
theorem typed_witness : ∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList typedGoal ∧
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tags r) multiple
      (· = graph2004 [header] (by decide)) (· = g) := by
  obtain ⟨⟨g,pg,e⟩,all⟩ := AliasJoint.projected pair tags r multiple (xs := [header])
    (ys := typedGoal) (by decide) (by decide +kernel)
  exact ⟨g,pg,e,all g pg e⟩

theorem duplicates :
    graph2004 [c,c] (by decide) = graph2004 [c] (by decide) :=
  graph2004_congr (by simp)

include pair in
theorem witness : Rdf2004.Consistent (rdf o AliasJoint.admitted tags r) multiple
    (· = graph2004 [c] (by decide)) :=
  AliasJoint.consistent pair tags r multiple (xs := [c]) (by decide) (by decide +kernel)

include pair in
theorem countermodel :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tags r) multiple
      (· = graph2004 [c,c] (by decide)) (· = graph2004 goal (by decide)) :=
  AliasJoint.nonentailment pair tags r multiple (xs := [c,c]) (ys := goal)
    (by decide) (by decide) (by decide +kernel)

/-! ## WebOnt-Restriction-006

The resource-only replay does not process the typed literal in the
conclusion. The existing transcription retains its RDF 2004 spelling.
Prove consistency of the exact premise and apply the pair theorem.
-/
open FirstOmission.LiteralTests (restrictionPremise restrictionGoal)

private def restrictionTriples : List Triple :=
  [⟨.iri ⟨"http://www.w3.org/2002/03owlt/Restriction/premises006#x",rfl⟩,rdfType,.iri owlThing⟩,
   ⟨.iri ⟨"http://www.w3.org/2002/03owlt/Restriction/premises006#p",rfl⟩,rdfType,.iri owlObjectProperty⟩]

include pair in
theorem restriction_consistent : Rdf2004.Consistent (rdf o AliasJoint.admitted tags r) multiple
    (· = restrictionPremise) := by
  let D := rdf o AliasJoint.admitted tags r
  have safe : (graph2004 restrictionTriples (by decide)).Valid D.syntaxRules :=
    AliasInput.valid (σ := D.syntaxRules) (fun _ h => .inr h) (by decide) (by decide +kernel)
  have sub : restrictionPremise.Subset (graph2004 restrictionTriples (by decide)) := by
    rintro t (rfl | rfl)
    · exact ⟨trivial,.head _⟩
    · exact ⟨trivial,.tail _ (.head _)⟩
  obtain ⟨p,h⟩ := interpretation o pair _ tags r AliasJoint.vocabulary (fun _ => nil)
    (fun _ => False) (fun _ h => h.elim) multiple
  refine ⟨_,_,_,p,_,h,?_⟩
  rintro g rfl
  constructor
  · have covered := AliasSearch.covered D Toy.vocab (xs := restrictionTriples) (by decide) safe
    have smaller := covered.mono sub
    rintro t (rfl | rfl)
    · exact smaller _ (.inl rfl)
    · exact smaller _ (.inr rfl)
  · refine ⟨fun _ => nil,?_⟩
    have pred := (classOf (M := family o pair) (fun _ => nil) 1 (prop 0)).mpr
      ((member_ip _).mpr ⟨.inl 0,rfl⟩)
    rintro t (rfl | rfl)
    · exact ⟨pred,h.tables.vocabulary.classes.thing.2 _⟩
    · exact ⟨pred,(classOf (M := family o pair) (fun _ => nil) 1 (prop 24)).mpr
        ((member_ip _).mpr ⟨.inl 24,rfl⟩)⟩

include pair in
theorem restriction_countermodel :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tags r) multiple
      (· = restrictionPremise) (· = restrictionGoal) := by
  intro ent
  exact FirstOmission.LiteralTests.webOnt_Restriction_006
    (D := rdf o AliasJoint.admitted tags r) (fun _ _ h =>
      ((entry o AliasJoint.admitted tags r).mp h).1) multiple
    ⟨restriction_consistent pair tags r multiple,ent⟩

#print axioms restriction_consistent
#print axioms restriction_countermodel
#print axioms header_witness
#print axioms typed_witness
#print axioms empty_document
#print axioms restriction_control
#print axioms binary_disjoint
#print axioms distinct_facets
#print axioms strict_subproperty
#print axioms duplicates
#print axioms witness
#print axioms countermodel
end L4Factoidal.OWL.RdfBased.Model.Expanded.Tests
