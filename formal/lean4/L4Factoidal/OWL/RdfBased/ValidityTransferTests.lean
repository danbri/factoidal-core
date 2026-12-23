/-
A proof of a sequent and evidence of a well-formed semantic test
have different obligations under OWL 2 Conformance §3.1.2.
-/
import L4Factoidal.OWL.RdfBased.ValidityTransfer

namespace L4Factoidal.OWL.RdfBased.ValidityTransfer.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck

private def top : Triple := ⟨.iri owlThing,rdfType,.iri owlClass⟩
private def bottom : Triple := ⟨.iri owlThing,rdfType,.iri owlNothing⟩
private def link : Triple := ⟨.bnode "r",owlOnProperty,.iri rdfType⟩
private def first : Triple := ⟨.bnode "s",rdfFirst,.iri owlThing⟩

#guard positive [] []
#guard positive [top] [top]
#guard positive [top,top] [top]
#guard !negative [top] [top]
-- Any graph entails itself, even one without a model.
#guard (ResourceEvidence.consequence [bottom] [bottom]).isSome
#guard !positive [bottom] [bottom]
-- A countermodel already satisfies the premise. The conclusion
-- must have an independent model.
#guard AliasJoint.counter [] [first,bottom]
#guard !negative [] [first,bottom]
#guard !negative [] [link,bottom]

-- A nonempty collection can exist at the same datatype map
-- where another interpretation has no rdf:first edges.
private def singleton : List Triple := [first,⟨.bnode "s",rdfRest,.iri rdfNil⟩]

#guard negative [] singleton
#guard !negative singleton singleton
#guard !negative [] (bottom :: singleton)
#guard ResourceModels.find singleton == some .classList

theorem optional_collection {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    Rdf2004.ValidReading (specification o r) multiple .negative
      (· = graph2004 [] (by decide +kernel))
      (· = graph2004 singleton (by decide +kernel)) :=
  Rdf2004.valid_negative_iff.mpr
    ⟨AliasJoint.nonentailment pair _ r multiple _ _ (by decide +kernel),
     ClassListCheck.consistent pair _ r multiple _ (by decide +kernel)⟩

#print axioms optional_collection

private def c : WfIri := ⟨"urn:example:C",rfl⟩
private def d : WfIri := ⟨"urn:example:D",rfl⟩
private def classes (q : WfIri) : List Triple :=
  [⟨.iri c,rdfType,.iri owlClass⟩,⟨.iri c,q,.iri d⟩,⟨.iri d,rdfType,.iri owlClass⟩]

#guard negative (classes owlEquivalentClass) (classes owlSameAs)
#guard !negative (classes owlEquivalentClass) (bottom :: classes owlSameAs)
#guard !negative (classes owlSameAs) (classes owlEquivalentClass)
#guard positive (classes owlSameAs) (classes owlEquivalentClass)

theorem equivalent_not_identical {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    Rdf2004.ValidReading (specification o r) multiple .negative
      (· = graph2004 (classes owlEquivalentClass) (by decide +kernel))
      (· = graph2004 (classes owlSameAs) (by decide +kernel)) :=
  Rdf2004.valid_negative_iff.mpr
    ⟨DistinctClasses.nonentailment pair _ r multiple _ _ (by decide +kernel),
     EmptyRangeCheck.consistent pair _ r multiple _ (by decide +kernel)⟩

#print axioms equivalent_not_identical

-- A typed restriction can be satisfiable without being forced into
-- existence. Both sides of this test use identical semantic parameters.
private def linked : List Triple :=
  [⟨.bnode "r",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "r",owlOnProperty,.iri VocabularyTables.owlTopObjectProperty⟩,
   ⟨.bnode "r",owlSomeValuesFrom,.iri owlThing⟩]

#guard negative [] linked
#guard !negative linked linked
#guard !negative [] (bottom :: linked)

theorem optional_restriction {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    Rdf2004.ValidReading (specification o r) multiple .negative
      (· = graph2004 [] (by decide +kernel))
      (· = graph2004 linked (by decide +kernel)) := by
  apply Rdf2004.valid_negative_iff.mpr
  have ok : AliasJointData.counter [] linked = true := by decide +kernel
  have old := AliasJointData.counter_sound pair r multiple ok
  exact ⟨(old.2.2 _ _ (project_resource (by decide +kernel : resourceOnly [] = true)) _ _
      (project_resource (by decide +kernel : resourceOnly linked = true))).2,
    RestrictionModelCheck.consistent pair _ r multiple _ (by decide +kernel)⟩

#print axioms optional_restriction

theorem presentation (xs ys : List Triple) :
    positive (xs ++ xs.reverse) ys.reverse = positive xs ys ∧
    negative (xs ++ xs.reverse) ys.reverse = negative xs ys :=
  ValidityTransfer.congr (by simp) (by simp)

#print axioms presentation
end L4Factoidal.OWL.RdfBased.ValidityTransfer.Tests
