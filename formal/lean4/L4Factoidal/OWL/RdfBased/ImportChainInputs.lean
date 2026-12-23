/-
Statement-level fixtures for WebOnt-imports-001, -002 and -003.
The harness checks the RDF/XML documents against these finite
presentations. Only their graph sets enter semantic questions.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.ImportChains
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology owlImports)

structure Sample where
  root : List Statement
  documents : List (WfIri × List Statement)
  goal : List Statement

def graph (ts : List Statement) : Graph2004 := fun t => t ∈ ts

def socrates : WfIri := ⟨"http://example.org/data#Socrates",rfl⟩
def source1 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/premises001",rfl⟩
def source3 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/premises003",rfl⟩
def doc1 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support001-A",rfl⟩
def doc2 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support002-A",rfl⟩
def doc3a : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support003-A",rfl⟩
def doc3b : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support003-B",rfl⟩
def man1 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support001-A#Man",rfl⟩
def man2 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support002-A#Man",rfl⟩
def man3 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support003-A#Man",rfl⟩
def person3 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support003-A#Person",rfl⟩
def mortal1 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support001-A#Mortal",rfl⟩
def mortal2 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support002-A#Mortal",rfl⟩
def mortal3 : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support003-B#Mortal",rfl⟩

def member (c : WfIri) : Statement := ⟨.iri socrates,rdfType,.iri c⟩
def link (x y : WfIri) : Statement := ⟨.iri x,owlImports,.iri y⟩
def hierarchy (doc c u : WfIri) : List Statement :=
  [⟨.iri doc,rdfType,.iri owlOntology⟩,⟨.iri c,rdfType,.iri owlClass⟩,
   ⟨.iri c,rdfsSubClassOf,.iri u⟩,⟨.iri u,rdfType,.iri owlClass⟩]

def sample1 : Sample where
  root := [link source1 doc1,member man1]
  documents := [(doc1,hierarchy doc1 man1 mortal1)]
  goal := [member mortal1]

/-- The namespace is used, and the test supplies the vocabulary
document. There is no import triple in the actual root. -/
def sample2 : Sample where
  root := [member man2]
  documents := [(doc2,hierarchy doc2 man2 mortal2)]
  goal := [member mortal2]

def firstSupport : List Statement :=
  link doc3a doc3b :: hierarchy doc3a man3 person3

def secondSupport : List Statement := hierarchy doc3b person3 mortal3

def sample3 : Sample where
  root := [link source3 doc3a,member man3]
  documents := [(doc3a,firstSupport),(doc3b,secondSupport)]
  goal := [member mortal3]

end L4Factoidal.OWL.RdfBased.ImportChains
