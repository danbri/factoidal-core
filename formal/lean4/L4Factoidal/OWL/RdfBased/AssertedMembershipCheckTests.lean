/-
Controls for Table 5.6 on projected RDF graphs. The two positive
premises reproduce the W3C cases up to blank-node labels. A failed
check records a limit of this refutation procedure.
-/
import L4Factoidal.OWL.RdfBased.AssertedMembershipCheck

namespace L4Factoidal.OWL.RdfBased.AssertedMembershipCheck.Tests
open L4Factoidal.RDF RL

-- Footnote-not-about-self
private def about : WfIri := ⟨"http://example.org/about",rfl⟩
private def note : WfIri := ⟨"http://example.org/footnote",rfl⟩
private def first : WfIri := ⟨"http://example.org/footenote1",rfl⟩
private def onAbout : Triple := ⟨.bnode "z",owlOnProperty,.iri about⟩
private def self : Triple :=
  ⟨.bnode "z",owlHasSelf,.literal ⟨⟨"true",xsdBoolean,none,none⟩,rfl⟩⟩
private def loop : Triple := ⟨.iri first,about,.iri first⟩
private def footnote : List Triple :=
  [⟨.iri note,owlDisjointWith,.bnode "z"⟩,⟨.iri first,rdfType,.iri note⟩,onAbout,self,loop]
private def declarations : List Triple :=
  [⟨.iri ⟨"http://example.org/",rfl⟩,rdfType,.iri VocabularyTables.owlOntology⟩,
   ⟨.iri about,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri about,⟨"http://www.w3.org/2000/01/rdf-schema#label",rfl⟩,.literal (Literal.string "about")⟩,
   ⟨.iri note,rdfType,.iri owlClass⟩,⟨.bnode "z",rdfType,.iri owlRestriction⟩]

#guard links footnote == [⟨.iri first,rdfType,.bnode "z"⟩]
#guard clash (declarations ++ footnote)
#guard clash (footnote.reverse ++ footnote)
#guard footnote.all fun t => !clash (footnote.erase t)
#guard !clash (⟨.iri first,about,.iri note⟩ :: footnote.erase loop)
#guard !clash (⟨.iri note,about,.iri note⟩ :: footnote.erase loop)
#guard !clash (⟨.bnode "other",owlOnProperty,.iri about⟩ :: footnote.erase onAbout)

-- An arbitrary object of owl:hasSelf activates the RDF-Based rule.
#guard clash (⟨.bnode "z",owlHasSelf,.iri note⟩ :: footnote.erase self)
#guard clash (⟨.bnode "z",owlHasSelf,.literal (Literal.string "x")⟩ :: footnote.erase self)

-- WebOnt-disjointWith-010
private def p : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/disjointWith/inconsistent010#p",rfl⟩
private def onP : Triple := ⟨.bnode "n",owlOnProperty,.iri p⟩
private def amount (k : WfIri) (n : String) : Triple :=
  ⟨.bnode "n",k,.literal ⟨⟨n,xsdIntIri,none,none⟩,rfl⟩⟩
private def one := amount owlMinCardinality "1"
private def witness : Triple := ⟨.bnode "x",p,.bnode "y"⟩
private def disjoint : List Triple :=
  [onP,one,⟨.bnode "n",owlDisjointWith,.bnode "n"⟩,witness]
private def typed : List Triple :=
  [⟨.bnode "n",rdfType,.iri owlRestriction⟩,⟨.iri p,rdfType,.iri owlObjectProperty⟩,
   ⟨.bnode "x",rdfType,.iri owlThing⟩,⟨.bnode "y",rdfType,.iri owlThing⟩]

#guard links disjoint == [⟨.bnode "x",rdfType,.bnode "n"⟩]
#guard clash (typed ++ disjoint)
#guard clash (disjoint.reverse ++ disjoint)
#guard disjoint.all fun t => !clash (disjoint.erase t)
#guard clash (amount owlMinCardinality "+01" :: disjoint.erase one)
#guard clash (⟨.bnode "x",p,.literal (Literal.string "value")⟩ :: disjoint.erase witness)
#guard !clash (amount owlMinCardinality "2" :: disjoint.erase one)
#guard !clash (amount owlMinCardinality "1.0" :: disjoint.erase one)
#guard !clash (amount owlMinQualifiedCardinality "1" :: disjoint.erase one)
#guard !clash (amount owlCardinality "1" :: disjoint.erase one)
#guard !clash (amount owlMaxCardinality "1" :: disjoint.erase one)
#guard !clash (⟨.bnode "n",owlOnProperty,.iri about⟩ :: disjoint.erase onP)
#guard !clash (⟨.bnode "x",p,.tripleTerm (.iri note) about (.iri note)⟩ :: disjoint)

theorem reorder (xs : List Triple) : clash (xs.reverse ++ xs) = clash xs :=
  clash_congr (by simp)

#print axioms reorder
end L4Factoidal.OWL.RdfBased.AssertedMembershipCheck.Tests
