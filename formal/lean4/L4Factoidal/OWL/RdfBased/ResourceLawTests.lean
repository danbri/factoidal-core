/-
Regression controls for the executable client of RDF-Based Semantics.
Failures of a sufficient test leave the semantic question open.
-/
import L4Factoidal.OWL.RdfBased.ResourceEvidence

namespace L4Factoidal.OWL.RdfBased.ResourceLaw.Tests
open L4Factoidal.RDF RL SharedRestrictionCheck

#guard relationLaws.length == 83
#guard propertyLaws.length == 54
#guard conflicts.length == 16
private def laws := ResourceEvidence.laws
private def derives := check laws
private def clashes := refuted conflicts
private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def x : Subject := .bnode "x"
private def y : Subject := .bnode "y"
private def z : Subject := .bnode "z"
private def edge : Triple := ⟨x,p,subjTerm y⟩
private def changed : Triple := ⟨x,q,subjTerm y⟩
private def eq : Triple := ⟨.iri p,owlSameAs,.iri q⟩
private def equivalent : Triple := ⟨.iri p,owlEquivalentProperty,.iri q⟩

-- Identity permits substitution in predicate position. Equivalence
-- permits the same edge but does not identify the properties.
#guard derives [edge,eq] [changed]
#guard derives [edge,equivalent] [changed]
#guard !derives [equivalent] [eq]
#guard derives [equivalent] [⟨.iri q,rdfsSubPropertyOf,.iri p⟩]
#guard derives [] [⟨x,owlSameAs,subjTerm x⟩]
#guard !derives [] [⟨x,owlSameAs,subjTerm y⟩]
#guard !derives [] [⟨.iri p,owlSameAs,.iri p⟩]
#guard derives [edge] [⟨.iri p,owlSameAs,.iri p⟩]
#guard !derives [edge] [⟨.iri q,owlSameAs,.iri q⟩]
#guard derives [edge] []

-- Backtracking is necessary when the first candidate for the
-- intermediate variable fails the second antecedent.
private def trans : Triple := ⟨.iri p,rdfType,.iri owlTransitiveProperty⟩
private def yz : Triple := ⟨y,p,subjTerm z⟩
private def xz : Triple := ⟨x,p,subjTerm z⟩
#guard derives [trans,xz,edge] [edge]
#guard derives [trans,⟨x,p,.bnode "dead"⟩,edge,yz] [xz]
#guard !derives [trans,edge,⟨.bnode "dead",p,subjTerm z⟩] [xz]
#guard !derives [trans,edge,yz] [xz,⟨z,p,subjTerm x⟩]

private def sub : Triple := ⟨.iri p,rdfsSubPropertyOf,.iri q⟩
private def restr (kind : WfIri) : List Triple :=
  [⟨x,kind,subjTerm z⟩,⟨y,kind,subjTerm z⟩,
   ⟨x,owlOnProperty,.iri p⟩,⟨y,owlOnProperty,.iri q⟩,sub]
private def xy : Triple := ⟨x,rdfsSubClassOf,subjTerm y⟩
private def yx : Triple := ⟨y,rdfsSubClassOf,subjTerm x⟩
#guard derives (restr owlSomeValuesFrom) [xy]
#guard !derives (restr owlSomeValuesFrom) [yx]
#guard derives (restr owlAllValuesFrom) [yx]
#guard !derives (restr owlAllValuesFrom) [xy]
#guard !derives ((restr owlSomeValuesFrom).take 4) [xy]

-- No property means no Table 5.6 existential, even with Nothing.
private def empty : Triple := ⟨x,owlSomeValuesFrom,.iri owlNothing⟩
private def onP : Triple := ⟨x,owlOnProperty,.iri p⟩
private def inside : Triple := ⟨z,rdfType,subjTerm x⟩
-- An all-values restriction on a superclass applies to each edge
-- of an instance. Neither the inclusion nor the edge can be reversed.
private def allV : Triple := ⟨y,owlAllValuesFrom,.iri q⟩
private def via : Triple := ⟨y,owlOnProperty,.iri p⟩
private def out : Triple := ⟨z,p,.bnode "out"⟩
private def required : Triple := ⟨.bnode "out",rdfType,.iri q⟩
#guard derives [allV,via,xy,inside,out] [required]
#guard !derives [allV,via,yx,inside,out] [required]
#guard !derives [allV,via,xy,inside,⟨.bnode "out",p,subjTerm z⟩] [required]
#guard !derives [allV,via,xy,inside] [required]

#guard clashes [empty,onP,inside]
#guard !clashes [empty,inside]
#guard !clashes [empty,onP]
#guard !clashes [empty,inside,⟨y,owlOnProperty,.iri p⟩]
#guard clashes [⟨x,owlDifferentFrom,subjTerm x⟩]
#guard !clashes [⟨x,owlDifferentFrom,subjTerm y⟩]
private def dis : Triple := ⟨.iri p,owlPropertyDisjointWith,.iri q⟩
#guard !clashes [equivalent,dis]
#guard clashes [equivalent,dis,edge]
#guard clashes [⟨.iri p,rdfType,.iri owlAsymmetricProperty⟩,
    ⟨.iri p,rdfType,.iri owlSymmetricProperty⟩,edge]
#guard !clashes [⟨.iri p,rdfType,.iri owlAsymmetricProperty⟩,
    ⟨.iri p,rdfType,.iri owlSymmetricProperty⟩]

theorem same_graph (xs ys : List Triple) :
    derives (xs ++ xs.reverse) ys.reverse = derives xs ys ∧
    clashes (xs.reverse ++ xs) = clashes xs :=
  ⟨check_congr _ (fun _ => by simp) (fun _ => by simp),
    refuted_congr _ (fun _ => by simp)⟩

-- Exercise the fully quantified result on an actual rule instance.
theorem identity {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 [edge,eq] (by decide))
      (· = graph2004 [changed] (by decide)) :=
  entails D multiple (laws := relationLaws) (xs := [edge,eq]) (ys := [changed])
    (by decide +kernel) (by decide) (by decide)

#guard ResourceEvidence.consequence [edge,eq] [changed] == some .implication
#guard ResourceEvidence.contradiction [empty,onP,inside] == some .conflict
#guard ResourceEvidence.contradiction [empty,inside] == none
#guard ResourceEvidence.contradiction [⟨x,rdfType,.iri owlNothing⟩] == some .clash
#guard ResourceEvidence.contradiction [] == none

#print axioms same_graph
#print axioms identity
end L4Factoidal.OWL.RdfBased.ResourceLaw.Tests
