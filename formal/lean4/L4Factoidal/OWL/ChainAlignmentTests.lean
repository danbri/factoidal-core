import L4Factoidal.OWL.ChainAlignment

/-! Table 1 adjacent pairs under Direct Semantics. Tests compare sets
of parsed axioms. A negative answer leaves logical equivalence open. -/
namespace L4Factoidal.OWL.ChainAlignment.Tests
open L4Factoidal.RDF Struct

private def u : WfIri := ⟨"urn:u",rfl⟩
private def v : WfIri := ⟨"urn:v",rfl⟩
private def w : WfIri := ⟨"urn:w",rfl⟩
private def a := ClassExpr.cls u
private def b := ClassExpr.cls v
private def c := ClassExpr.cls w
private def p := ObjPropExpr.prop u
private def q := ObjPropExpr.inverse v
private def r := ObjPropExpr.prop w
private def x := Individual.named u
private def y := Individual.named v
private def z := Individual.named w
private def i := Individual.named ⟨"urn:i",rfl⟩
private def j := Individual.named ⟨"urn:j",rfl⟩
private def tag := Annotation.mk [] u (.iri v)
private def decl := Axiom.declaration [] .cls u
private def doc (xs : List Axiom) : Ontology := { axioms := xs }
private def classes := Axiom.equivalentClasses []
private def same := Axiom.sameIndividual []
private def op := Axiom.equivalentObjectProperties []
private def dp := Axiom.equivalentDataProperties []
private def abc := doc [classes [a,b,c]]
private def pairs := doc [classes [a,b],classes [b,c]]

-- Original structural equivalence includes permutation and repetition
-- within an operand set. Pair expansion adds a separate route to proof.
#guard !(AxiomAlignment.check abc pairs).accepts
#guard check abc pairs
#guard check pairs abc
#guard check abc (doc [classes [b,c,a,b]])
#guard check abc (doc [decl,classes [c,b],classes [b,a],classes [b,c]])
#guard check (doc [.equivalentClasses [tag] [a,b,c]])
  (doc [.equivalentClasses [tag] [a,b],.equivalentClasses [tag] [b,c]])
#guard check (doc [classes [.intersection [a,b], c, b]])
  (doc [classes [.intersection [b,a],c],classes [b,c]])
#guard !check abc (doc [classes [a,b]])
#guard !check abc (doc [classes [a,b],.subClassOf [] b c])
#guard !check abc (doc [classes [a,b],classes [b,c],.subClassOf [] c (.complement a)])

-- Shared anonymous individuals keep the same identifier in every pair.
#guard check (doc [.sameIndividual [tag] [x,y,z]])
  (doc [.sameIndividual [tag] [x,y],.sameIndividual [tag] [y,z]])
#guard check (doc [same [x,y,z,i,j]])
  (doc [same [i,j],same [z,i],same [x,y],same [y,z]])
#guard check (doc [same [x,.anon "n",z]]) (doc [same [x,.anon "n"],same [.anon "n",z]])
#guard !check (doc [same [x,.anon "n",z]]) (doc [same [x,.anon "n"],same [.anon "m",z]])
#guard !check (doc [same [x,y,z]]) (doc [same [x,y],same [y,i]])
#guard !check (doc [same [x,y,z]]) (doc [same [x,y],.differentIndividuals [] [y,z]])

-- Property equivalence uses all members, including inverse expressions.
-- Property composition still observes the order of its arguments.
#guard check (doc [op [p,q,r]]) (doc [op [q,p],op [r,q]])
#guard check (doc [dp [u,v,w]]) (doc [dp [u,v],dp [w,v]])
#guard !check (doc [op [p,q,r]]) (doc [op [p,.prop v],op [.prop v,r]])
#guard !check (doc [dp [u,v,w]]) (doc [dp [u,v]])
private def ordered := Axiom.subObjectPropertyOf [] (.chain [p,q]) r
private def swapped := Axiom.subObjectPropertyOf [] (.chain [q,p]) r
#guard check (doc [ordered,classes [a,b,c]]) (doc [classes [a,b],ordered,classes [b,c]])
#guard !check (doc [ordered,classes [a,b,c]]) (doc [classes [a,b],swapped,classes [b,c]])

-- Adjacent inequalities or disjointness conditions need not extend to
-- all pairs. Imports require prior resolution in both documents.
#guard !check (doc [.disjointClasses [] [a,b,c]])
  (doc [.disjointClasses [] [a,b],.disjointClasses [] [b,c]])
#guard !check (doc [.differentIndividuals [] [x,y,z]])
  (doc [.differentIndividuals [] [x,y],.differentIndividuals [] [y,z]])
#guard !check {abc with imports := [u]} pairs
#guard !check abc {pairs with imports := [u]}
#guard !check {abc with imports := [u]} {abc with imports := [u]}

end L4Factoidal.OWL.ChainAlignment.Tests
