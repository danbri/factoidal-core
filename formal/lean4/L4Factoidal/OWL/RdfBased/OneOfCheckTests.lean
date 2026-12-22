import L4Factoidal.OWL.RdfBased.OneOfCheck

/-! Controls for finite enumeration witnesses. Declining a test
leaves the model-theoretic answer open. -/
namespace L4Factoidal.OWL.RdfBased.OneOfCheck.Tests
open L4Factoidal.RDF RL SharedRestrictionCheck

private def a : WfIri := ⟨"urn:A",rfl⟩
private def b : WfIri := ⟨"urn:B",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def z : WfIri := ⟨"urn:z",rfl⟩
private def p : WfIri := ⟨"urn:p",rfl⟩
private def edge (s q o : WfIri) : Triple := ⟨.iri s,q,.iri o⟩
private def enumerates (c : WfIri) (s : String) : Triple := ⟨.iri c,owlOneOf,.bnode s⟩
private def hd (s : String) (u : WfIri) : Triple := ⟨.bnode s,rdfFirst,.iri u⟩
private def tl (s t : String) : Triple := ⟨.bnode s,rdfRest,.bnode t⟩
private def last (s : String) : Triple := ⟨.bnode s,rdfRest,.iri rdfNil⟩
private def left := [enumerates a "a",hd "a" x,tl "a" "a1",hd "a1" y,last "a1"]
private def right := [enumerates b "b",hd "b" y,tl "b" "b1",hd "b1" x,last "b1"]
private def both := edge z rdfType a :: (left ++ right)
private def result := edge z rdfType b

-- A complete enumeration gives every member, without requiring
-- rdf:type triples for cells, members or the class itself.
#guard check left [edge x rdfType a,edge y rdfType a]
#guard !check left [edge x rdfType a,edge a rdfType a]
#guard !check left.dropLast [edge x rdfType a]
#guard check (tl "a" "dead" :: left) [edge y rdfType a]
#guard check (hd "a" z :: left) [edge z rdfType a,edge x rdfType a]
#guard !check [enumerates a "a",hd "a" x,tl "a" "a"] [edge x rdfType a]
#guard !check (⟨.iri a,p,.literal (Literal.string "x")⟩ :: left) [edge x rdfType a]
#guard !check left [⟨.iri x,rdfType,.literal (Literal.string "a")⟩]

-- Membership transfers by inclusion. The source member z is not
-- syntactically a list element, and no unique-name premise applies.
#guard check both [result]
#guard check both [edge a rdfsSubClassOf b,edge b rdfsSubClassOf a]
#guard check both [edge a owlEquivalentClass b]
#guard check (both.reverse ++ both) [result,result]
#guard !check (left ++ right) [result]
private def singleton := [enumerates a "a",hd "a" x,last "a"]
private def proper := edge z rdfType a :: (singleton ++ right)
#guard check proper [result,edge a rdfsSubClassOf b]
#guard !check proper [edge b rdfsSubClassOf a]
#guard !check proper [edge a owlEquivalentClass b]
#guard !check (edge z rdfType b :: (singleton ++ right)) [edge z rdfType a]

-- Empty, singleton and repeated-term lists impose the same upper
-- bound of one distinct value on a property range or domain.
private def empty := edge a owlOneOf rdfNil
private def dom := edge p rdfsDomain a
private def rng := edge p rdfsRange a
private def func := edge p rdfType owlFunctionalProperty
private def inv := edge p rdfType owlInverseFunctionalProperty
private def repeated := [enumerates a "a",hd "a" x,tl "a" "a1",hd "a1" x,last "a1"]
private def anon := [enumerates a "a",⟨.bnode "a",rdfFirst,.bnode "item"⟩,last "a"]
#guard check (empty :: right) [edge a rdfsSubClassOf b]
#guard !check (empty :: right) [edge x rdfType a]
#guard check [dom,rng,empty] [func,inv]
#guard check (rng :: anon) [func]
#guard check (dom :: anon) [inv]
#guard check (dom :: repeated) [inv]
#guard check (repeated ++ right) [edge a rdfsSubClassOf b]
#guard !check (dom :: anon) [func]
#guard !check (rng :: anon) [inv]
#guard !check (rng :: left) [func]
#guard !check (dom :: left) [inv]

theorem same_graph (xs ys : List Triple) :
    check (xs.reverse ++ xs) (ys ++ ys.reverse) = check xs ys :=
  check_congr (fun _ => by simp) (fun _ => by simp)

theorem transfer {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 both (by decide))
      (· = graph2004 [result] (by decide)) :=
  entails D multiple (xs := both) (ys := [result]) (by decide +kernel) (by decide) (by decide)

theorem singleton_range {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 (rng :: anon) (by decide))
      (· = graph2004 [func] (by decide)) :=
  entails D multiple (xs := rng :: anon) (ys := [func]) (by decide +kernel)
    (by decide) (by decide)

#print axioms same_graph
#print axioms transfer
#print axioms singleton_range
end L4Factoidal.OWL.RdfBased.OneOfCheck.Tests
