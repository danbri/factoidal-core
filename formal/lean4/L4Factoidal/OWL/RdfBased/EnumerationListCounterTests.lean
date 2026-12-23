import L4Factoidal.OWL.RdfBased.EnumerationListCounter

/-! WebOnt-unionOf-003 with shortened names. In the example model,
the classes A, B and C are the same singleton. The members of C are
exactly the union of the members of A and B. No list represents that
union by an owl:unionOf edge from C. -/
namespace L4Factoidal.OWL.RdfBased.EnumerationListCounter.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004)
open VocabularyTables (owlOntology)

private def a : WfIri := ⟨"urn:A",rfl⟩
private def b : WfIri := ⟨"urn:B",rfl⟩
private def c : WfIri := ⟨"urn:C",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def header : Triple := ⟨.bnode "ontology",rdfType,.iri owlOntology⟩

private def singleton (k member : WfIri) (cell : BNodeId) : List Triple :=
  [⟨.iri k,rdfType,.iri owlClass⟩,⟨.iri k,owlOneOf,.bnode cell⟩,
   ⟨.bnode cell,rdfFirst,.iri member⟩,⟨.bnode cell,rdfRest,.iri rdfNil⟩,
   ⟨.iri member,rdfType,.iri owlThing⟩]

private def members : List Triple :=
  [⟨.iri c,owlOneOf,.bnode "h"⟩,
   ⟨.bnode "h",rdfFirst,.iri x⟩,⟨.bnode "h",rdfRest,.bnode "t"⟩,
   ⟨.bnode "t",rdfFirst,.iri y⟩,⟨.bnode "t",rdfRest,.iri rdfNil⟩]

private def premise : List Triple :=
  [header,⟨.iri c,rdfType,.iri owlClass⟩] ++ singleton a x "u" ++ singleton b y "v" ++ members

private def edge : Triple := ⟨.iri c,owlUnionOf,.bnode "h"⟩
private def goal : List Triple :=
  [header,⟨.iri a,rdfType,.iri owlClass⟩,⟨.iri b,rdfType,.iri owlClass⟩,
   ⟨.iri c,rdfType,.iri owlClass⟩,edge,
   ⟨.bnode "h",rdfFirst,.iri a⟩,⟨.bnode "h",rdfRest,.bnode "t"⟩,
   ⟨.bnode "t",rdfFirst,.iri b⟩,⟨.bnode "t",rdfRest,.iri rdfNil⟩]

#guard check premise goal
#guard check (premise.reverse ++ premise) (goal ++ goal.reverse)
#guard check premise [edge]
#guard check premise [⟨.iri c,owlUnionOf,.iri rdfNil⟩]
#guard !check premise [⟨.bnode "u",owlUnionOf,.bnode "h"⟩]
#guard !check premise [⟨.iri owlThing,owlUnionOf,.bnode "h"⟩]
#guard !check premise [⟨.iri c,owlOneOf,.bnode "h"⟩]
#guard !check (⟨.iri x,owlDifferentFrom,.iri y⟩ :: premise) goal
#guard !check [] goal

-- The consistency witness can supply a cell independently. The
-- countermodel client is scoped to premises asserting a list edge.
private def noEdges : List Triple := [⟨.iri c,owlOneOf,.iri RDFS.rdfsLiteral⟩]
#guard EnumerationListCheck.check noEdges
#guard !check noEdges goal

theorem same_graph (xs ys : List Triple) :
    check (xs.reverse ++ xs) (ys ++ ys.reverse) = check xs ys :=
  check_congr (fun _ => by simp) (fun _ => by simp)

open Model.Expanded in
/-- Table 5.4 would force the edge for a reading of the two
singleton classes. This interpretation lacks precisely such a
reading, as allowed without Table 8.1 sequence comprehension. -/
theorem missing_pair {M : Family} (lit : WfLiteral → U M) (s : U M) :
    ¬ SeqIs (ClassList.interp lit) s [cls 8,cls 8] := by
  intro read
  apply no_union lit s
  refine ((ClassList.boolean lit).unionOf (cls 8) s _ read).mpr
    ⟨ClassList.isClass lit 8,?_,?_⟩
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hz
    exact hz.symm ▸ ClassList.isClass lit 8
  · intro v
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self,exists_eq_left]

theorem counterexample {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    ¬ Rdf2004.Entails (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 members (by decide +kernel)) (· = graph2004 [edge] (by decide +kernel)) :=
  nonentailment xml tag r multiple _ _ (by decide +kernel)

#print axioms same_graph
#print axioms missing_pair
#print axioms counterexample
end L4Factoidal.OWL.RdfBased.EnumerationListCounter.Tests
