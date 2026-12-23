/-
WebOnt-description-logic-910. The subgraph used here omits domain,
range, the ontology header and declarations other than functionality.
The missing links and matching products below test the limits of this
search. They do not establish consistency of the remaining graphs.
-/
import L4Factoidal.OWL.RdfBased.ProductCardinalityCheck

namespace L4Factoidal.OWL.RdfBased.ProductCardinalityCheck.Tests
open L4Factoidal.RDF Spec2004 RL

private def root : Subject :=
  .iri ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#only-d",rfl⟩
private def rows : Subject :=
  .iri ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#cardinality-N",rfl⟩
private def cells : Subject :=
  .iri ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#cardinality-N-times-M",rfl⟩
private def p : Subject :=
  .iri ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#p-N-to-1",rfl⟩
private def q : Subject :=
  .iri ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#q-M-to-1",rfl⟩
private def r : Subject :=
  .iri ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#r-N-times-M-to-1",rfl⟩
private def invP : Subject :=
  .iri ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#invP-1-to-N",rfl⟩
private def invQ : Subject :=
  .iri ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#invQ-1-to-M",rfl⟩
private def invR : Subject :=
  .iri ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#invR-N-times-M-to-1",rfl⟩
private def d : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent910#d",rfl⟩

private def single : List Triple :=
  [⟨root,owlOneOf,.bnode "list"⟩, ⟨.bnode "list",rdfFirst,.iri d⟩,
   ⟨.bnode "list",rdfRest,.iri rdfNil⟩]

private def count (v n : String) : Triple :=
  ⟨.bnode v,owlCardinality,.literal ⟨⟨n,xsdInteger,none,none⟩,rfl⟩⟩

private def path (a b src dst : Subject) (u v n : String) : List Triple :=
  [⟨a,rdfType,.iri owlFunctionalProperty⟩, ⟨a,owlInverseOf,b.toTerm⟩,
   ⟨src,owlEquivalentClass,.bnode u⟩, ⟨.bnode u,owlOnProperty,a.toTerm⟩,
   ⟨.bnode u,owlSomeValuesFrom,dst.toTerm⟩, ⟨dst,owlEquivalentClass,.bnode v⟩,
   ⟨.bnode v,owlOnProperty,b.toTerm⟩, count v n]

private def diagram (n m k : String) : List Triple :=
  single ++ path p invP rows root "a" "b" n ++ path q invQ cells rows "c" "e" m ++
    path r invR cells root "f" "g" k

private def core := diagram "20" "30" "601"

#guard clash core
#guard clash core.reverse
#guard clash (core ++ core)
#guard clash (core.reverse ++ core).eraseDups
#guard core.all fun t => !clash (core.erase t)
#guard !clash (diagram "20" "30" "600")
#guard clash (diagram "20" "30" "599")
#guard clash (diagram "0" "1000000000000" "1")
#guard !clash (diagram "0" "1000000000000" "0")
#guard !clash (diagram "3" "5" "15")
#guard clash (diagram "+003" "5" "16")
#guard !clash (diagram "3.0" "5" "16")
#guard !clash (diagram "3" "-5" "16")

-- A subclass inclusion suffices at the inverse bound. The existential
-- restriction requires equality of extensions in this argument.
private def dst : Triple := ⟨rows,owlEquivalentClass,.bnode "e"⟩
private def src : Triple := ⟨cells,owlEquivalentClass,.bnode "c"⟩
private def inv : Triple := ⟨q,owlInverseOf,invQ.toTerm⟩
#guard clash (⟨rows,rdfsSubClassOf,.bnode "e"⟩ :: core.erase dst)
#guard !clash (⟨.bnode "e",rdfsSubClassOf,rows.toTerm⟩ :: core.erase dst)
#guard !clash (⟨cells,rdfsSubClassOf,.bnode "c"⟩ :: core.erase src)
#guard clash (⟨.bnode "c",owlEquivalentClass,cells.toTerm⟩ :: core.erase src)
#guard clash (⟨invQ,owlInverseOf,q.toTerm⟩ :: core.erase inv)
#guard !clash (⟨q,owlInverseOf,invP.toTerm⟩ :: core.erase inv)
#guard !clash (⟨.bnode "g",owlMinCardinality,(count "g" "601").o⟩ ::
  core.erase (count "g" "601"))

-- Additional candidates do not obscure a valid proof. String ambiguity
-- elsewhere is harmless, but an RDF 1.2 triple term has no such preimage.
#guard clash (count "g" "600" :: core)
#guard clash (⟨.bnode "g",owlOnProperty,.bnode "other"⟩ :: core)
#guard clash (⟨.bnode "list",rdfRest,.bnode "list"⟩ :: core)
#guard clash (⟨.iri d,d,.literal (Literal.string "other")⟩ :: core)
#guard !clash (⟨.iri d,d,.tripleTerm p d q.toTerm⟩ :: core)

theorem reorder (xs : List Triple) : clash (xs.reverse ++ xs) = clash xs :=
  clash_congr (by simp)

#print axioms reorder
end L4Factoidal.OWL.RdfBased.ProductCardinalityCheck.Tests
