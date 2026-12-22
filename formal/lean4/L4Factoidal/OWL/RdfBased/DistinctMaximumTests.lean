/-
WebOnt-maxCardinality-001. The three different object names become
three distinct resources only with all three inequalities present.
-/
import L4Factoidal.OWL.RdfBased.DistinctMaximum

namespace L4Factoidal.OWL.RdfBased.DistinctMaximum.Tests
open L4Factoidal.RDF RL

private def x : Subject := .iri ⟨"http://www.w3.org/2002/03owlt/maxCardinality/inconsistent001#sb1",rfl⟩
private def a : Subject := .iri ⟨"http://www.w3.org/2002/03owlt/maxCardinality/inconsistent001#ob1",rfl⟩
private def b : Subject := .iri ⟨"http://www.w3.org/2002/03owlt/maxCardinality/inconsistent001#ob2",rfl⟩
private def c : Subject := .iri ⟨"http://www.w3.org/2002/03owlt/maxCardinality/inconsistent001#ob3",rfl⟩
private def q : WfIri := ⟨"http://www.w3.org/2002/03owlt/maxCardinality/inconsistent001#prop",rfl⟩
private def z : Subject := .bnode "b1"

private def member : Triple := ⟨x,rdfType,z.toTerm⟩
private def onP : Triple := ⟨z,owlOnProperty,.iri q⟩
private def natural (s : String) : Term := .literal ⟨⟨s,xsdNonNegativeInteger,none,none⟩,rfl⟩
private def bound (s : String) : Triple := ⟨z,owlMaxCardinality,natural s⟩
private def edge (a : Subject) : Triple := ⟨x,q,a.toTerm⟩
private def ne (a b : Subject) : Triple := ⟨a,owlDifferentFrom,b.toTerm⟩

private def fixture : List Triple :=
  [⟨.bnode "b0",rdfType,.iri VocabularyTables.owlOntology⟩,member,
   ⟨z,rdfType,.iri owlRestriction⟩,bound "2",onP,edge a,edge b,edge c,
   ne a b,ne a c,ne b c,⟨.iri q,rdfType,.iri owlObjectProperty⟩]

#guard clash fixture
#guard clash (fixture.reverse ++ fixture)

private def three := [member,onP,edge a,edge b,edge c]
private def differences := [ne b a,ne a c,ne c b]

-- Either orientation supplies an inequality. Property declarations are optional.
#guard clash (bound "+002" :: three ++ differences)
#guard !clash (bound "3" :: three ++ differences)
#guard !clash (bound "200000000000000000000000000000" :: three ++ differences)
#guard !clash (bound "2" :: three ++ [ne a b,ne b c,ne b a])
#guard !clash (bound "2" :: three ++ [ne a b,ne a c])
#guard !clash (bound "2" :: three ++ [ne a c,ne b c])
#guard !clash (bound "2" :: three ++ three)
#guard !clash ([member,onP,bound "2",edge a,edge b,edge b] ++ differences)
#guard !clash ([member,onP,bound "2",edge a,edge b,⟨z,q,c.toTerm⟩] ++ differences)
#guard !clash ([member,onP,bound "2",edge a,edge b,⟨x,owlOnProperty,c.toTerm⟩] ++ differences)
#guard !clash (⟨z,owlMaxCardinality,.literal (Literal.string "2")⟩ :: three ++ differences)

-- Blanks and IRIs use the same semantics for pairwise distinction.
private def d : Subject := .bnode "fourth"
private def four := three ++ differences ++ [edge d,ne a d,ne d b,ne d c]
#guard clash (bound "3" :: four)
#guard !clash (bound "4" :: four)
#guard clash [member,onP,bound "0",edge d]
#guard !clash [member,onP,bound "1",edge d,edge d]
#guard clash [member,onP,bound "1",edge d,edge c,ne d c]

-- Only the successors belonging to the specified class are counted.
private def tag (a : Subject) : Triple := ⟨a,rdfType,.bnode "class"⟩
private def qualifiedThree : List Triple :=
  [⟨z,owlMaxQualifiedCardinality,natural "2"⟩,⟨z,owlOnClass,.bnode "class"⟩,
   tag a,tag b] ++ three ++ differences
#guard !clash qualifiedThree
#guard clash (tag c :: qualifiedThree)
#guard !clash (⟨c,rdfType,.bnode "other"⟩ :: qualifiedThree)
#guard !clash (⟨x,q,.tripleTerm x q a.toTerm⟩ :: fixture)

theorem reorder (xs : List Triple) : clash (xs.reverse ++ xs.reverse) = clash xs :=
  clash_congr (by simp)

#print axioms reorder
end L4Factoidal.OWL.RdfBased.DistinctMaximum.Tests
