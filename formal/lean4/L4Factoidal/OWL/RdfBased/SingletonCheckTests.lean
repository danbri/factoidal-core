import L4Factoidal.OWL.RdfBased.SingletonModel
import L4Factoidal.OWL.RdfBased.SingletonCounter
import L4Factoidal.OWL.RdfBased.NominalCheck
import L4Factoidal.OWL.RdfBased.IdentityLaws
import L4Factoidal.OWL.RdfBased.TestInputs

/-! Local names throughout. The checker sees the triple set, including
the final edge and all list cells. A failed proposal leaves the
consistency of the graph open. -/
namespace L4Factoidal.OWL.RdfBased.SingletonCheck.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004)

private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def c : WfIri := ⟨"urn:c",rfl⟩
private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def d : WfIri := ⟨"urn:d",rfl⟩
private def z : WfIri := ⟨"urn:z",rfl⟩
private def edge (s r o : WfIri) : Triple := ⟨.iri s,r,.iri o⟩
private def hd (s : String) (u : WfIri) : Triple := ⟨.bnode s,rdfFirst,.iri u⟩
private def tl (s t : String) : Triple := ⟨.bnode s,rdfRest,.bnode t⟩
private def pair := [hd "s" a,tl "s" "t",hd "t" b,(⟨.bnode "t",rdfRest,.iri rdfNil⟩ : Triple)]
private def header : Triple := ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩
private def range (k : WfIri) : List Triple :=
  [header,edge q rdfType k,⟨.iri q,rdfsRange,.bnode "range"⟩,
   ⟨.bnode "range",rdfType,.iri owlClass⟩,⟨.bnode "range",owlOneOf,.bnode "s"⟩,
   edge a q a,edge b q b,edge a rdfType owlThing,edge b rdfType owlThing] ++ pair

private def six : List Triple :=
  [⟨.iri c,owlOneOf,.bnode "1"⟩,hd "1" ⟨"urn:u",rfl⟩,tl "1" "2",
   hd "2" ⟨"urn:v",rfl⟩,tl "2" "3",
   hd "3" ⟨"urn:x",rfl⟩,tl "3" "4",hd "4" ⟨"urn:y",rfl⟩,tl "4" "s"] ++ pair
private def links : List Triple :=
  [header,edge c rdfType owlClass,edge d rdfType owlClass,
   edge p rdfType owlObjectProperty,edge q rdfType owlObjectProperty,
   edge p rdfsDomain c,edge q owlInverseOf p,edge a p z,
   ⟨.iri d,owlEquivalentClass,.bnode "r"⟩,⟨.bnode "r",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "r",owlOnProperty,.iri q⟩,⟨.bnode "r",owlSomeValuesFrom,.iri owlThing⟩]
private def graph := links ++ six

#guard check (range owlSymmetricProperty)
#guard check (range owlInverseFunctionalProperty)
#guard check graph
#guard check (graph.reverse ++ graph)
#guard check (edge z rdfType d :: graph)
#guard !check (edge a owlDifferentFrom b :: graph)
#guard !check (edge p rdfType owlIrreflexiveProperty :: graph)
#guard !check (tl "t" "1" :: graph)
#guard !check (⟨.bnode "r",owlAllValuesFrom,.iri owlThing⟩ :: graph)
#guard !check (⟨.bnode "s",rdfFirst,.literal (Literal.string "x")⟩ :: graph)

theorem same_graph (xs : List Triple) :
    plan (xs.reverse ++ xs) = plan xs ∧ check (xs.reverse ++ xs) = check xs :=
  ⟨plan_congr (fun _ => by simp),check_congr (fun _ => by simp)⟩

private def exampleRange := range owlInverseFunctionalProperty
private def consequence := [header,edge q rdfType owlSymmetricProperty]

#guard NominalCheck.check exampleRange consequence

-- The extra anonymous structures need their own witnesses. These
-- omissions are compatible with the characteristic consequences.
private def independent := edge z rdfType owlThing :: exampleRange
private def more : List Triple :=
  [⟨.iri q,rdfsDomain,.bnode "k"⟩,⟨.bnode "k",owlOneOf,.bnode "u"⟩,
   hd "u" a,tl "u" "v",hd "v" b,tl "v" "w",hd "w" z,⟨.bnode "w",rdfRest,.iri rdfNil⟩]
private def restriction : List Triple :=
  [⟨.iri a,rdfType,.bnode "r"⟩,⟨.bnode "r",owlOnProperty,.iri q⟩,
   ⟨.bnode "r",owlSomeValuesFrom,.iri owlThing⟩]
#guard SingletonCounter.check independent (consequence ++ more)
#guard SingletonCounter.check independent [hd "w" z]
#guard !SingletonCounter.check independent [hd "w" RDFS.rdfsClass]
#guard !SingletonCounter.check independent consequence
#guard !SingletonCounter.check independent [hd "w" a]
#guard !SingletonCounter.check independent [⟨.bnode "w",rdfFirst,.bnode "z"⟩]
#guard SingletonCounter.check (range owlSymmetricProperty) restriction
#guard !SingletonCounter.check graph restriction

private theorem accepted : check exampleRange = true := by decide +kernel

/-- This subgoal asks for symmetry. It does not ask for an additional
anonymous class or the existence of another list. -/
theorem positive {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.ValidReading (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple .positive
      (· = graph2004 exampleRange (resource accepted))
      (· = graph2004 consequence (by decide +kernel)) := by
  have ok : NominalCheck.check exampleRange consequence = true := by decide +kernel
  exact Rdf2004.valid_positive_iff.mpr ⟨NominalCheck.entails _ _ ok _ _,
    consistent xml tag r multiple _ accepted⟩

private def target := [header,edge z rdfType d,edge d rdfType owlClass]

private theorem six_accepted : check graph = true := by decide +kernel

/-- The named individual is a member in every interpretation by the
inverse and restriction conditions. A separate model witnesses that
the six-position premise itself is consistent. -/
theorem inverse_positive {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.ValidReading (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple .positive
      (· = graph2004 graph (resource six_accepted))
      (· = graph2004 target (by decide +kernel)) := by
  have ok : ResourceLaw.check ResourceLaw.extensionLaws graph target = true := by decide +kernel
  exact Rdf2004.valid_positive_iff.mpr ⟨ResourceLaw.entails _ _ ok _ _,
    consistent xml tag r multiple _ six_accepted⟩

#print axioms six_accepted
#print axioms inverse_positive
#print axioms same_graph
#print axioms accepted
#print axioms positive
end L4Factoidal.OWL.RdfBased.SingletonCheck.Tests
