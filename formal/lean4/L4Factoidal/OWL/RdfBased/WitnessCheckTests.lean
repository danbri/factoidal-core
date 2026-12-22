/-
A single assignment must satisfy the entire conclusion. These tests
also exercise the implications used with instantiated triples.
-/
import L4Factoidal.OWL.RdfBased.ResourceEvidence

namespace L4Factoidal.OWL.RdfBased.WitnessCheck.Tests
open L4Factoidal.RDF RL SharedRestrictionCheck

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def edge (s r o : WfIri) : Triple := ⟨.iri s,r,.iri o⟩
private def ty (s o : WfIri) := edge s rdfType o
private def incoming : Triple := ⟨.iri x,p,.bnode "w"⟩
private def outgoing : Triple := ⟨.bnode "w",q,.iri y⟩
private def goal := [incoming,outgoing]
private def shared := [edge x p a, edge a q y]
private def split := [edge x p a, edge b q y]

#guard check [] shared goal
#guard check [] shared.reverse (goal ++ goal)
#guard !check [] split goal
#guard check [] split [incoming,⟨.bnode "v",q,.iri y⟩]
#guard check [] shared [outgoing]
#guard !check [] shared [⟨.bnode "w",p,.bnode "w"⟩]
#guard ResourceEvidence.consequence [edge x p a]
  [incoming,⟨.bnode "w",rdfType,.iri owlThing⟩] == some .substitution
#guard ResourceEvidence.consequence split goal == none
#guard !check ResourceEvidence.laws shared [ty b owlThing]

private def prove := ResourceLaw.check ResourceEvidence.laws
private def ne := edge x owlDifferentFrom y
private def values := edge a owlDifferentFrom b
private def func := ty p owlFunctionalProperty
private def inv := ty p owlInverseFunctionalProperty
private def ex := [edge x p a, edge y p b]

#guard prove (func :: values :: ex) [ne]
#guard !prove (func :: ex) [ne]
#guard !prove (func :: ne :: ex) [values]
#guard prove (inv :: ne :: ex) [values]
#guard !prove (inv :: ex) [values]
#guard !prove (inv :: values :: ex) [ne]
#guard prove [edge a owlSameAs b,ty a owlClass] [edge a owlEquivalentClass b]
#guard !prove [edge a owlEquivalentClass b,ty a owlClass] [edge a owlSameAs b]
#guard prove [edge x p a,ty p owlSymmetricProperty] [ty p owlObjectProperty,edge a p x]

private def predicate (r c v : WfIri) :=
  [edge r rdfsDomain x,ty r owlFunctionalProperty,edge x owlEquivalentClass c,
   edge c owlOnProperty r,edge c owlHasValue v]
private def fixed := predicate p a y ++ predicate q b y
private def equivalent := edge p owlEquivalentProperty q
#guard prove fixed [equivalent]
#guard !prove (predicate p a x ++ predicate q b y) [equivalent]
#guard !prove (fixed.erase func) [equivalent]
#guard !prove (fixed.erase (edge q rdfsDomain x)) [equivalent]
#guard !prove fixed [edge p owlSameAs q]

theorem one_assignment {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 shared (by decide))
      (· = graph2004 goal (by decide)) :=
  verified_entails D multiple (laws := []) (σ := fun _ => .iri a)
    (by decide +kernel) (by decide) (by decide)

theorem same_graph (laws : List ResourceLaw.Law) (xs ys : List Triple) :
    check laws (xs.reverse ++ xs) ys.reverse = check laws xs ys :=
  check_congr laws (by simp) (by simp)

#print axioms one_assignment
#print axioms same_graph

end L4Factoidal.OWL.RdfBased.WitnessCheck.Tests
