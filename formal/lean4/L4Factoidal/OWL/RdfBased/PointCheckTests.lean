/-
Controls for the RDF-Based inconsistency client. Removing a premise
tests that a particular refutation is no longer found. These controls
do not certify the existence of an interpretation.
-/
import L4Factoidal.OWL.RdfBased.PointCheck

namespace L4Factoidal.OWL.RdfBased.PointCheck.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004 resourceOnly compatible_resource project_resource)

private def q : WfIri := ⟨"urn:q",rfl⟩
private def u : WfIri := ⟨"urn:u",rfl⟩
private def f : WfIri := ⟨"urn:f",rfl⟩
private def c : WfIri := ⟨"urn:c",rfl⟩
private def d : WfIri := ⟨"urn:d",rfl⟩

private def someQ : List Triple :=
  [⟨.bnode "x",rdfType,.bnode "r"⟩,
   ⟨.bnode "r",owlOnProperty,.iri q⟩,⟨.bnode "r",owlSomeValuesFrom,.iri c⟩]

private def allQ : List Triple :=
  [⟨.bnode "x",rdfType,.bnode "s"⟩,
   ⟨.bnode "s",owlOnProperty,.iri q⟩,⟨.bnode "s",owlAllValuesFrom,.iri d⟩]

private def apart : Triple := ⟨.iri c,owlDisjointWith,.iri d⟩

-- An existential requires an actual resource. A universal alone
-- permits an empty relation. Different blank nodes may coincide
-- but the conditions at x cannot be assumed at another node.
private def impossible := apart :: (someQ ++ allQ)
#guard check impossible
#guard check (impossible.reverse ++ impossible)
#guard !check (apart :: allQ)
#guard !check (someQ ++ allQ)
#guard !check (apart :: (someQ ++ ⟨.bnode "y",rdfType,.bnode "s"⟩ :: allQ.tail))

-- Failure of a universal requires a counterexample to its filler.
private def counterexample : List Triple :=
  [⟨.bnode "x",rdfType,.bnode "t"⟩,⟨.bnode "t",owlComplementOf,.bnode "s"⟩]
#guard check (counterexample ++ allQ.tail ++ [⟨.iri owlThing,rdfsSubClassOf,.iri d⟩])
#guard !check (counterexample ++ allQ.tail)

-- The two witnesses need not coincide without a functional superproperty.
private def two : List Triple :=
  apart :: someQ ++ [⟨.bnode "x",rdfType,.bnode "s"⟩,⟨.bnode "s",owlOnProperty,.iri u⟩,
     ⟨.bnode "s",owlSomeValuesFrom,.iri d⟩,⟨.iri q,rdfsSubPropertyOf,.iri f⟩,
     ⟨.iri u,rdfsSubPropertyOf,.iri f⟩]
private def functional : Triple := ⟨.iri f,rdfType,.iri owlFunctionalProperty⟩
#guard check (functional :: two)
#guard !check (functional :: two.dropLast)
#guard !check two

-- An asserted edge can give a witness through an inverse property.
private def source : List Triple :=
  [⟨.bnode "x",rdfType,.bnode "t"⟩,⟨.bnode "t",owlComplementOf,.bnode "r"⟩,
   ⟨.bnode "y",u,.bnode "x"⟩,⟨.bnode "y",rdfType,.iri c⟩] ++ someQ.tail
private def inv : Triple := ⟨.iri u,owlInverseOf,.iri q⟩
#guard check (inv :: source)
#guard !check source
#guard !check (inv :: source.dropLast)

-- Two q steps and transitivity force an edge back through u.
private def nested : List Triple :=
  inv :: apart :: (someQ ++
    [⟨.bnode "x",rdfType,.iri d⟩,⟨.iri c,rdfsSubClassOf,.bnode "s"⟩,
     ⟨.bnode "s",owlOnProperty,.iri q⟩,⟨.bnode "s",owlSomeValuesFrom,.bnode "t"⟩,
     ⟨.bnode "t",owlOnProperty,.iri u⟩,⟨.bnode "t",owlAllValuesFrom,.iri c⟩])
private def transitive : Triple := ⟨.iri q,rdfType,.iri owlTransitiveProperty⟩
#guard check (transitive :: nested)
#guard !check (transitive :: nested.tail)
#guard !check nested

-- Kernel reduction uses the displayed presentation and a single
-- unbranched search, independent of the client's presentation sort.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem certificate : search impossible ⟨1,false,0⟩ = true := by decide +kernel

theorem either_mode {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 impossible (by decide)) := by
  rintro ⟨v,i,l,p,embed,sem,sat⟩
  have hx : resourceOnly impossible = true := by decide
  have truth := ((sem.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hx l)).mp
    (sat _ rfl)).2
  rw [project_resource hx] at truth
  obtain ⟨a,holds⟩ := truth
  exact search_false sem.tables holds certificate

#print axioms either_mode
end L4Factoidal.OWL.RdfBased.PointCheck.Tests
