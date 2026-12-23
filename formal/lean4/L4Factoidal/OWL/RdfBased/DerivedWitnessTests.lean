import L4Factoidal.OWL.RdfBased.DerivedWitness

/-! OWL 2 RDF-Based Semantics §4.5. A shortened WebOnt-differentFrom-002
premise has an ontology header and an AllDifferent list. The conclusion
combines the header with a consequence of the list. -/
namespace L4Factoidal.OWL.RdfBased.DerivedWitness.Tests
open L4Factoidal.RDF RL
open VocabularyTables (owlOntology)

private def wilma : WfIri := ⟨"urn:Wilma",rfl⟩
private def barney : WfIri := ⟨"urn:Barney",rfl⟩
private def header (b : String) : Triple := ⟨.bnode b,rdfType,.iri owlOntology⟩
private def list (last : Term) : List Triple :=
  [header "source",
   ⟨.bnode "g",rdfType,.iri owlAllDifferent⟩,
   ⟨.bnode "g",owlDistinctMembers,.bnode "a"⟩,
   ⟨.bnode "a",rdfFirst,.iri wilma⟩,
   ⟨.bnode "a",rdfRest,.bnode "b"⟩,
   ⟨.bnode "b",rdfFirst,last⟩,
   ⟨.bnode "b",rdfRest,.iri rdfNil⟩]
private def premise := list (.iri barney)
private def apart (x : Subject) : Triple := ⟨x,owlDifferentFrom,.iri wilma⟩
private def target (label : String) := [header label,apart (.iri barney)]

#guard check premise (target "source")
#guard !fallback premise (target "source")
#guard fallback premise (target "conclusion")
#guard check premise (target "conclusion")
-- The target header uses the spelling of a premise list cell.
#guard check premise (target "a")
#guard check (premise.reverse ++ premise) (target "a" ++ target "a")
-- A witness for the inequality itself is found among derived facts.
#guard check (list (.bnode "x")) [header "h",apart (.bnode "y")]
-- This route only handles resource graphs with a blank in the conclusion.
#guard !check premise [apart (.iri barney)]
#guard !check (list (.literal (Literal.string "bad"))) (target "h")

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def edge (b : String) (r : WfIri) : Triple := ⟨.bnode b,r,.iri barney⟩
private def splitEdges := [edge "one" p,edge "two" q]
private def shared (b : String) := [edge b p,edge b q]

-- Each triple has a witness. A shared blank requires one witness for both.
#guard check splitEdges [edge "x" p]
#guard check splitEdges [edge "x" q]
#guard check splitEdges [edge "x" p,edge "y" q]
#guard !check splitEdges (shared "x")
#guard !check splitEdges (shared "one")
#guard check (shared "one") (shared "x")

theorem same_graph (xs ys : List Triple) :
    check (xs.reverse ++ xs) (ys ++ ys.reverse) = check xs ys :=
  check_congr (fun _ => by simp) (fun _ => by simp)

#print axioms same_graph
end L4Factoidal.OWL.RdfBased.DerivedWitness.Tests
