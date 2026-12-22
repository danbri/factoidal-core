import L4Factoidal.OWL.RdfBased.NominalCheck
import L4Factoidal.OWL.RdfBased.NominalWitnesses

/-! Exercise the normative checker independently of the conditional
witness theorems. A missing witness leaves entailment open. -/
namespace L4Factoidal.OWL.RdfBased.NominalCheck.Tests
open L4Factoidal.RDF RL SharedRestrictionCheck

private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def c : WfIri := ⟨"urn:c",rfl⟩
private def z : WfIri := ⟨"urn:z",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def edge (s p o : WfIri) : Triple := ⟨.iri s,p,.iri o⟩
private def hd (s : String) (u : WfIri) : Triple := ⟨.bnode s,rdfFirst,.iri u⟩
private def tl (s t : String) : Triple := ⟨.bnode s,rdfRest,.bnode t⟩
private def last (s : String) : Triple := ⟨.bnode s,rdfRest,.iri rdfNil⟩
private def header : Triple := ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩
private def pair := [hd "s" a,tl "s" "t",hd "t" b,last "t"]
private def sym := edge q rdfType owlSymmetricProperty
private def trans := edge q rdfType owlTransitiveProperty
private def inv := edge q rdfType owlInverseFunctionalProperty
private def left := edge a q a
private def right := edge b q b
private def links : List Triple :=
  [header,⟨.iri q,rdfsRange,.bnode "range"⟩,⟨.bnode "range",owlOneOf,.bnode "s"⟩]
private def source := [left,right] ++ links ++ pair

#guard check (inv :: source) [header,sym]
#guard check (sym :: source) [header,trans]
#guard check (inv :: source) [⟨.iri q,rdfsDomain,.bnode "range"⟩]
#guard check ([inv,edge c q a] ++ source) [edge c owlSameAs a]
#guard !check (inv :: source) [edge c owlSameAs a]
#guard !check source [sym]
#guard !check (sym :: source.tail) [trans]
#guard !check (inv :: source.tail) [sym]
#guard !check (sym :: source.dropLast) [trans]
#guard !check ([sym,left,right,edge c q c] ++ links ++ pair.dropLast ++
  [tl "t" "u",hd "u" c,last "u"]) [trans]

-- Even when all names occur, symmetry does not itself supply a class
-- and three-cell sequence witness for a new anonymous domain.
private def declared := [edge a rdfType owlThing,edge b rdfType owlThing,edge c rdfType owlThing]
private def extended : List Triple := [header,sym,⟨.iri q,rdfsDomain,.bnode "domain"⟩,
  ⟨.bnode "domain",rdfType,.iri owlClass⟩,⟨.bnode "domain",owlOneOf,.bnode "s"⟩,
  hd "s" a,tl "s" "t",hd "t" b,tl "t" "u",hd "u" c,last "u",left] ++ declared
#guard !check ([inv] ++ source ++ declared) extended

-- Reusing the spelling of a premise blank node cannot turn it into
-- an existential restriction. If a shared witness is already given,
-- all the other triples can be retained while adding transitivity.
private def restriction (s : String) : List Triple :=
  [⟨.iri a,rdfType,.bnode s⟩,⟨.bnode s,rdfType,.iri owlRestriction⟩,
   ⟨.bnode s,rdfType,.iri owlClass⟩,⟨.bnode s,owlOnProperty,.iri q⟩,
   ⟨.bnode s,owlSomeValuesFrom,.iri owlThing⟩]
#guard !check (sym :: source) (header :: trans :: restriction "range")
#guard check (sym :: (source ++ restriction "r")) (header :: trans :: restriction "r")
#guard !check (sym :: (source ++ (restriction "r").take 3 ++ (restriction "u").drop 3))
  (header :: trans :: restriction "r")

-- Both directions of elimination. Mere union membership cannot
-- select a disjunct. Two different complement nodes do not combine.
private def disj : Triple := ⟨.iri c,VocabularyTables.owlDisjointUnionOf,.bnode "s"⟩
private def main := [header,edge a rdfType owlClass,edge b rdfType owlClass,
  disj,edge z rdfType c] ++ pair
private def excluded (d : WfIri) : Triple := ⟨.bnode "neg",owlComplementOf,.iri d⟩
private def outside : Triple := ⟨.iri z,rdfType,.bnode "neg"⟩
private def premise := outside :: excluded b :: main
private def goal := [header,edge a rdfType owlClass,edge z rdfType a]

#guard check premise goal
#guard check (premise ++ premise.reverse) goal.reverse
#guard check (outside :: excluded a :: main) [edge z rdfType b]
#guard !check main goal
#guard !check (excluded b :: main) goal
#guard !check (⟨.iri z,rdfType,.bnode "other"⟩ :: excluded b :: main) goal
#guard !check (outside :: excluded a :: main) goal
#guard !check (premise.dropLast ++ [tl "t" "u",hd "u" q,last "u"]) goal

theorem same_graph (xs ys : List Triple) :
    check (xs.reverse ++ xs) (ys ++ ys.reverse) = check xs ys :=
  check_congr (fun _ => by simp) (fun _ => by simp)

theorem select_member {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 premise (by decide))
      (· = graph2004 goal (by decide)) :=
  entails D multiple (xs := premise) (ys := goal) (by decide +kernel) (by decide) (by decide)

theorem property_only {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 (sym :: source) (by decide))
      (· = graph2004 [trans] (by decide)) :=
  entails D multiple (xs := sym :: source) (ys := [trans]) (by decide +kernel)
    (by decide) (by decide)

#print axioms same_graph
#print axioms select_member
#print axioms property_only
end L4Factoidal.OWL.RdfBased.NominalCheck.Tests
