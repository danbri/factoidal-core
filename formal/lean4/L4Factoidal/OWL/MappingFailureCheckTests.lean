import L4Factoidal.OWL.MappingFailureCheck

/-! Concrete graph controls. No RDF/XML parser or test labels enter
the certificate. Removing an obstruction need not establish a parse. -/
namespace L4Factoidal.OWL.Mapping.FailureCheck.Tests
open L4Factoidal.RDF HeaderFailureCheck

private def root : WfIri := ⟨"urn:test:root",rfl⟩
private def child : WfIri := ⟨"urn:test:import",rfl⟩
private def op : WfIri := ⟨"http://owl2.test/rules#op",rfl⟩
private def x : WfIri := ⟨"http://owl2.test/rules#X",rfl⟩
private def y : WfIri := ⟨"http://owl2.test/rules#Y",rfl⟩
private def c : WfIri := ⟨"http://owl2.test/rules#Cb",rfl⟩
private def head := typeTriple (.bnode "o") owlOntology
private def other := typeTriple (.iri child) owlOntology
private def link : Triple := ⟨.bnode "o",owlImports,.iri child⟩

private def files (xs ys : List Triple) : Fetch := fun i =>
  if i == root then some (.ofList xs)
  else if i == child then some (.ofList ys)
  else none

private def run (xs : List Triple) (ys : List Triple := []) :=
  find (files xs ys) root

-- A missing retrieval is distinct from a retrieved graph without
-- a header. A supplied graph can be a headerless include.
#guard (find (fun _ => none) root).isNone
#guard run [] == some .missingHeader
#guard run [head,other] == some .ambiguousHeader
#guard run [head,head] == none
#guard run [head,link] [other,head] == some (.importHeader child)
#guard run [head] [other,head] == none
#guard run [head,link] [other] == none
#guard run [head,link] [] == none
#guard find (files [head] [other,head]) child == some .ambiguousHeader

private def second : WfIri := ⟨"urn:test:second",rfl⟩
private def link₂ : Triple := ⟨.bnode "o",owlImports,.iri second⟩
private def ambiguousImports (xs : List Triple) : Fetch := fun u =>
  if u == second then some (.ofList [head,other]) else files xs [other,head] u

#guard find (ambiguousImports [head,link₂,link]) root == some (.importHeader child)
#guard find (ambiguousImports [link,link₂,head,link₂]) root == some (.importHeader child)

-- The conclusion of New-Feature-ObjectPropertyChain-BJP-003 omits
-- the object property declaration. The premise does not supply
-- declarations to the standalone conclusion.
private def p : WfIri := ⟨"http://example.org/p",rfl⟩
private def a : WfIri := ⟨"http://example.org/a",rfl⟩
private def b : WfIri := ⟨"http://example.org/c",rfl⟩
private def fact : Triple := ⟨.iri a,p,.iri b⟩
private def decl := typeTriple (.iri p) owlObjectProperty

#guard run [head,fact] [other,decl] == some .assignment
#guard run [head,decl,fact] == none
#guard run [head,link,fact] [other,decl] == none
#guard run [head,link,fact] [other,head] == some (.importHeader child)
#guard run [head,fact,⟨.bnode "o",owlImports,.bnode "local"⟩] == none
#guard run [head,fact,⟨.iri a,owlImports,.literal (Literal.string "child")⟩] == none

-- A class target can supply a domain but cannot by itself supply a
-- datatype range (FS2RDF-domain-range-simple-ar).
private def data := typeTriple (.iri p) owlDatatypeProperty
private def cls := typeTriple (.iri b) owlClass

#guard run [head,data,cls,⟨.iri p,rdfsRange,.iri b⟩] == some .assignment
#guard run [head,data,cls,⟨.iri p,rdfsDomain,.iri b⟩] == none
#guard run [head,decl,cls,⟨.iri p,rdfsRange,.iri b⟩] == none

-- owl2-rl-anonymous-individual and owl2-rl-valid-oneof.
private def i : WfIri := ⟨"http://owl2.test/rules#I",rfl⟩
private def anon := [head,typeTriple (.iri op) owlObjectProperty,
  typeTriple (.iri i) owlNamedIndividual,⟨.bnode "s",op,.iri i⟩]
private def enum := [head,typeTriple (.iri c) owlClass,typeTriple (.iri x) owlNamedIndividual,
  typeTriple (.iri y) owlNamedIndividual,⟨.bnode "d",rdfsSubClassOf,.iri c⟩,
  ⟨.bnode "d",owlOneOf,.bnode "first"⟩,⟨.bnode "first",rdfFirst,.iri x⟩,
  ⟨.bnode "first",rdfRest,.bnode "next"⟩,⟨.bnode "next",rdfFirst,.iri y⟩,
  ⟨.bnode "next",rdfRest,.iri rdfNil⟩]

#guard run (typeTriple (.bnode "s") owlNamedIndividual :: anon) == some .blankNode
#guard run anon == none
#guard run enum == some .blankNode
#guard run (typeTriple (.bnode "d") owlClass :: enum) == none

-- A bad terminator (New-Feature-Rational-002) and a retained list
-- type with a literal member (WebOnt-oneOf-004) have distinct causes.
private def rdfNs : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#",rfl⟩
private def list (last : WfIri) : List Triple :=
  [head,typeTriple (.bnode "d") rdfsDatatype,⟨.bnode "d",owlOneOf,.bnode "cell"⟩,
   ⟨.bnode "cell",rdfFirst,.literal (Literal.string "datum")⟩,⟨.bnode "cell",rdfRest,.iri last⟩]
private def cycle : List Triple :=
  [head,typeTriple (.bnode "d") rdfsDatatype,⟨.bnode "d",owlOneOf,.bnode "cell"⟩,
   ⟨.bnode "cell",rdfFirst,.literal (Literal.string "datum")⟩,⟨.bnode "cell",rdfRest,.bnode "cell"⟩]

#guard run (list rdfNs) == some .listNoSequence
#guard run (typeTriple (.bnode "cell") rdfList :: list rdfNil) == some .list
#guard run (list rdfNil) == none
#guard ListFailure.checkAny cycle
#guard run cycle == none

theorem presentation (xs ys : List Triple) :
    run (xs.reverse ++ xs) (ys ++ ys.reverse) = run xs ys := by
  have left : FiniteGraph.ofList (xs.reverse ++ xs) = .ofList xs :=
    FiniteGraph.ofList_eq_iff.mpr (by simp)
  have right : FiniteGraph.ofList (ys ++ ys.reverse) = .ofList ys :=
    FiniteGraph.ofList_eq_iff.mpr (by simp)
  apply find_congr
  funext u
  simp only [den,files,left,right]

private def input (xs ys : List Triple) : RdfInput WfIri :=
  ⟨True,root,some,den (files xs ys)⟩

theorem standalone : (input [head,fact] [other,decl]).PopulationFailure :=
  sound (fetch := files [head,fact] [other,decl]) (why := .assignment) rfl (by decide +kernel)

theorem ambiguous : (input [head,other] []).PopulationFailure :=
  sound (fetch := files [head,other] []) (why := .ambiguousHeader) rfl (by decide +kernel)

#print axioms presentation
#print axioms standalone
#print axioms ambiguous
end L4Factoidal.OWL.Mapping.FailureCheck.Tests
