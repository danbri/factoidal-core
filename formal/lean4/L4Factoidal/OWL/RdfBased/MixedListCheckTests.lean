import L4Factoidal.OWL.RdfBased.MixedListModel

/-! An independent transcription of the two graphs for WebOnt-Class-005.
The blank node names are local to each graph. A countermodel of the
entailment must be accompanied by a model of the non-conclusion. -/
namespace L4Factoidal.OWL.RdfBased.MixedListCheck.Tests
open L4Factoidal.RDF RL
open VocabularyTables (owlOntology owlDisjointUnionOf)
open SharedRestrictionCheck (graph2004)

private def c : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/Class/nonconclusions005#c",rfl⟩
private def x : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/Class/premises005#x",rfl⟩
private def header : Triple := ⟨.bnode "ontology",rdfType,.iri owlOntology⟩
private def premise : List Triple := [header,⟨.iri x,rdfType,.iri owlThing⟩]
private def goal : List Triple :=
  [header,⟨.iri c,rdfType,.iri owlClass⟩,
   ⟨.iri x,rdfType,.bnode "union"⟩,
   ⟨.bnode "union",rdfType,.iri owlClass⟩,
   ⟨.bnode "union",rdfType,.iri RDFS.rdfsClass⟩,
   ⟨.bnode "union",owlUnionOf,.bnode "head"⟩,
   ⟨.bnode "head",rdfFirst,.iri c⟩,
   ⟨.bnode "head",rdfRest,.bnode "tail"⟩,
   ⟨.bnode "tail",rdfFirst,.bnode "other"⟩,
   ⟨.bnode "tail",rdfRest,.iri rdfNil⟩,
   ⟨.bnode "other",rdfType,.iri owlClass⟩,
   ⟨.bnode "other",owlComplementOf,.iri c⟩]

#guard !ClassListCheck.check goal
#guard check goal
#guard check (goal.reverse ++ goal)
#guard check (⟨.bnode "head",rdfType,.iri RDFS.rdfList⟩ :: goal)
#guard check (⟨.bnode "union",owlDisjointUnionOf,.bnode "head"⟩ :: goal)
#guard check (⟨.bnode "other",owlIntersectionOf,.bnode "head"⟩ :: goal)
-- The complement can be presented in either direction.
#guard check (⟨.iri c,owlComplementOf,.bnode "other"⟩ :: goal)
-- The following additions conflict with this assignment. A refusal
-- makes no assertion about the existence of a different model.
#guard !check (⟨.iri x,rdfType,.bnode "other"⟩ :: goal)
#guard !check (⟨.bnode "head",rdfRest,.iri rdfNil⟩ :: goal)
#guard !check (⟨.bnode "head",rdfFirst,.iri owlNothing⟩ :: goal)
#guard !check (⟨.bnode "tail",rdfFirst,.literal (Literal.string "bad")⟩ :: goal)
#guard !check premise

theorem same_graph (xs : List Triple) :
    plan (xs.reverse ++ xs) = plan xs ∧ check (xs.reverse ++ xs) = check xs :=
  ⟨plan_congr (fun _ => by simp),check_congr (fun _ => by simp)⟩

private theorem accepted : check goal = true := by decide +kernel

theorem negative {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.ValidReading (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple .negative
      (· = graph2004 premise (by decide +kernel)) (· = graph2004 goal (resource accepted)) :=
  valid_negative xml tag r multiple _ _ (by decide +kernel) accepted

#print axioms same_graph
#print axioms accepted
#print axioms negative
end L4Factoidal.OWL.RdfBased.MixedListCheck.Tests
