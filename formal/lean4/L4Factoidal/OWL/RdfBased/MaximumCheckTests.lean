/-
W3C OWL 2 RDF-Based Semantics test suite, rdfbased-sem-restrict-
maxcard-inst-obj-{zero,one} and maxqcr-inst-obj-{zero,one}.
The checks for maximum one address the positive entailment tasks.
The corresponding consistency tasks require a model separately.
-/
import L4Factoidal.OWL.RdfBased.MaximumCheck

namespace L4Factoidal.OWL.RdfBased.MaximumCheck.Tests
open L4Factoidal.RDF RL

private def w : WfIri := ⟨"http://www.example.org#w",rfl⟩
private def z : WfIri := ⟨"http://www.example.org#z",rfl⟩
private def p : WfIri := ⟨"http://www.example.org#p",rfl⟩
private def c : WfIri := ⟨"http://www.example.org#c",rfl⟩
private def x : WfIri := ⟨"http://www.example.org#x",rfl⟩
private def x1 : WfIri := ⟨"http://www.example.org#x1",rfl⟩
private def x2 : WfIri := ⟨"http://www.example.org#x2",rfl⟩

private def num (s : String) : Term := .literal ⟨⟨s,xsdNonNegativeInteger,none,none⟩,rfl⟩
private def member : Triple := ⟨.iri w,rdfType,.iri z⟩
private def edge (a : WfIri) : Triple := ⟨.iri w,p,.iri a⟩
private def typeC (a : WfIri) : Triple := ⟨.iri a,rdfType,.iri c⟩
private def onP : Triple := ⟨.iri z,owlOnProperty,.iri p⟩
private def onC : Triple := ⟨.iri z,owlOnClass,.iri c⟩
private def bound (s : String) : Triple := ⟨.iri z,owlMaxCardinality,num s⟩
private def qbound (s : String) : Triple := ⟨.iri z,owlMaxQualifiedCardinality,num s⟩

private def zero := [member,edge x,bound "0",onP]
private def one := [member,edge x1,edge x2,bound "1",onP]
private def qzero := [member,edge x,typeC x,qbound "0",onP,onC]
private def qone := [member,edge x1,typeC x1,edge x2,typeC x2,qbound "1",onP,onC]
private def equal : Triple := ⟨.iri x1,owlSameAs,.iri x2⟩

#guard clash zero
#guard clash qzero
#guard consequence one [equal]
#guard consequence qone [equal]

-- One filler may occur twice. A positive bound still permits that filler.
#guard !clash (one ++ one)
#guard !clash qone
#guard !consequence [member,edge x1,edge x1,bound "1",onP] [equal]
#guard !consequence [member,edge x1,edge x2,bound "2",onP] [equal]
#guard !consequence one [equal,⟨.iri x1,owlSameAs,.iri x⟩]
#guard !consequence one [⟨.iri x1,owlDifferentFrom,.iri x2⟩]
#guard !consequence one []

-- The subject, predicate and restriction must agree across all the required facts.
#guard !clash [edge x,bound "0",onP]
#guard !clash [member,edge x,bound "0"]
#guard !clash [member,⟨.iri x,p,.iri w⟩,bound "0",onP]
#guard !consequence [member,edge x1,⟨.iri z,p,.iri x2⟩,bound "1",onP] [equal]
#guard !consequence [member,edge x1,⟨.iri w,c,.iri x2⟩,bound "1",onP] [equal]

-- Both fillers must have the indicated type for a qualified maximum.
#guard !clash [member,edge x,qbound "0",onP,onC]
#guard !clash [member,edge x,typeC x,qbound "0",onP]
#guard !consequence [member,edge x1,edge x2,typeC x1,qbound "1",onP,onC] [equal]
#guard !consequence [member,edge x1,edge x2,typeC x2,qbound "1",onP,onC] [equal]
#guard !consequence [member,edge x1,typeC x1,edge x2,⟨.iri x2,rdfType,.iri z⟩,
    qbound "1",onP,onC] [equal]

-- A single blank assignment must work across the restriction and its use.
private def blanks (r : BNodeId) : List Triple :=
  [⟨.bnode "a",rdfType,.bnode r⟩,⟨.bnode "a",p,.bnode "b"⟩,
   ⟨.bnode "b",rdfType,.bnode "class"⟩,⟨.bnode "r",owlMaxQualifiedCardinality,num "-0"⟩,
   ⟨.bnode "r",owlOnProperty,.iri p⟩,⟨.bnode "r",owlOnClass,.bnode "class"⟩]
#guard clash (blanks "r")
#guard !clash (blanks "other")

-- An unrelated bare string is compatible with either preimage, but
-- using a string for the numeral itself supplies no numeric evidence.
#guard consequence (⟨.iri w,c,.literal (Literal.string "1")⟩ :: one) [equal]
#guard !clash [member,edge x,⟨.iri z,owlMaxCardinality,.literal (Literal.string "0")⟩,onP]
#guard !clash (⟨.iri w,c,.tripleTerm (.iri w) p (.iri x)⟩ :: zero)
#guard !consequence (⟨.iri w,c,.literal ⟨⟨"a",rdfDirLangString,some "en",some .rtl⟩,rfl⟩⟩
    :: one) [equal]

theorem reorder (xs ys : List Triple) :
    clash (xs.reverse ++ xs) = clash xs ∧
    consequence (xs.reverse ++ xs) (ys ++ ys.reverse) = consequence xs ys := by
  have source : ∀ t, t ∈ xs.reverse ++ xs ↔ t ∈ xs := by simp
  have goal : ∀ t, t ∈ ys ++ ys.reverse ↔ t ∈ ys := by simp
  exact ⟨clash_congr source,consequence_congr source goal⟩

#print axioms reorder
end L4Factoidal.OWL.RdfBased.MaximumCheck.Tests
