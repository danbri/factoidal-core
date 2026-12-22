/-
Regression cases for OWL 2 §2.1 structural comparison of axioms and annotations.
These exercise identity of syntax, including trees outside OWL 2 DL.
-/
import L4Factoidal.OWL.StructuralAxiomComparison

namespace L4Factoidal.OWL.Struct.Structural.AxiomComparisonTests
open L4Factoidal.RDF

private def u : WfIri := ⟨"urn:u", rfl⟩
private def v : WfIri := ⟨"urn:v", rfl⟩
private def p : ObjPropExpr := .prop u
private def q : ObjPropExpr := .inverse v
private def a : Individual := .named u
private def b : Individual := .anon "urn:u"
private def c : ClassExpr := .cls u
private def d : ClassExpr := .cls v
private def dr : DataRange := .datatype xsdInteger
private def ds : DataRange := .datatype xsdString
private def tagged : WfLiteral := ⟨⟨"a@b", rdfLangString, some "en", none⟩, rfl⟩
private def expanded : WfLiteral := ⟨⟨"a@b@en", DS.rdfPlainLiteral, none, none⟩, rfl⟩
private def integer (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩

private def note : Annotation := .mk [] u (.iri v)
private def ref : Annotation := .mk [] v (.anon "urn:u")
private def nested : Annotation := .mk [note, ref] u (.lit tagged)
private def reordered : Annotation := .mk [ref, note, ref] u (.lit expanded)

-- Axiom annotations and annotations on annotations are both unordered.
#guard sameAxiom (.declaration [nested, note] .cls u)
  (.declaration [note, reordered, nested] .cls u)
#guard !sameAxiom (.declaration [nested] .cls u)
  (.declaration [.mk [note] u (.lit expanded)] .cls u)
#guard !sameAxiom (.declaration [nested] .cls u)
  (.declaration [.mk [note, ref] v (.lit expanded)] .cls u)
#guard !sameAxiom (.declaration [ref] .cls u) (.declaration [.mk [] v (.iri u)] .cls u)
#guard !sameAxiom (.declaration [] .cls u) (.declaration [note] .cls u)
#guard !sameAxiom (.declaration [note] .cls u) (.declaration [] .cls u)
#guard !sameAxiom (.declaration [] .cls u) (.declaration [] .datatype u)

-- Set equality applies to every operand group independently, including keys.
#guard sameAxiom (.equivalentClasses [] [c, .union [c,d]])
  (.equivalentClasses [] [.union [d,c], c, .union [c,d]])
#guard sameAxiom (.hasKey [] (.intersection [c,d]) [p,q] [u,v])
  (.hasKey [] (.intersection [d,c]) [q,p,q] [v,u,u])
#guard !sameAxiom (.hasKey [] c [p] [v]) (.hasKey [] c [.prop v] [u])
#guard !sameAxiom (.hasKey [] c [p,q] [u,v]) (.hasKey [] c [p,q] [v])
#guard !sameAxiom (.hasKey [] c [q] [u,v]) (.hasKey [] c [p,q] [u,v])
#guard sameAxiom (.differentIndividuals [] [a,b]) (.differentIndividuals [] [b,a,a])
#guard !sameAxiom (.sameIndividual [] [a,b]) (.sameIndividual [] [b,b])
#guard sameAxiom (.datatypeDefinition [] u (.union [dr, ds]))
  (.datatypeDefinition [] u (.union [ds, dr, ds]))

-- Property chains preserve order and multiplicity. Named associations retain roles.
#guard !sameAxiom (.subObjectPropertyOf [] (.chain [p,q]) p)
  (.subObjectPropertyOf [] (.chain [q,p]) p)
#guard !sameAxiom (.subObjectPropertyOf [] (.chain [p,q]) p)
  (.subObjectPropertyOf [] (.chain [p,p,q]) p)
#guard !sameAxiom (.inverseObjectProperties [] p q) (.inverseObjectProperties [] q p)
#guard !sameAxiom (.subClassOf [] c d) (.subClassOf [] d c)
#guard !sameAxiom (.objectPropertyAssertion [] p a b) (.objectPropertyAssertion [] p b a)
#guard !sameAxiom (.objectPropertyCharacteristic [] .functional p)
  (.objectPropertyCharacteristic [] .inverseFunctional p)

-- §5.7 abbreviations are expanded. Numeric equality is not structural identity.
#guard sameAxiom (.annotationAssertion [] u a (.lit tagged))
  (.annotationAssertion [] u a (.lit expanded))
#guard sameAxiom (.dataPropertyAssertion [] u a tagged) (.dataPropertyAssertion [] u a expanded)
#guard !sameAxiom (.negativeDataPropertyAssertion [] u a (integer "1"))
  (.negativeDataPropertyAssertion [] u a (integer "+1"))

-- An example of every constructor. Check reflexivity and every ordered pair
-- of distinct constructors, including positive and negative property assertions.
private def separate : List Axiom → Bool
  | [] => true
  | x :: xs => sameAxiom x x && xs.all (fun y => !sameAxiom x y && !sameAxiom y x) && separate xs

#guard separate
  [.declaration [] .cls u, .subClassOf [] c d, .equivalentClasses [] [c,d],
   .disjointClasses [] [c,d], .disjointUnion [] u [c,d],
   .subObjectPropertyOf [] (.single p) q, .equivalentObjectProperties [] [p,q],
   .disjointObjectProperties [] [p,q], .inverseObjectProperties [] p q,
   .objectPropertyDomain [] p c, .objectPropertyRange [] p c,
   .objectPropertyCharacteristic [] .functional p, .subDataPropertyOf [] u v,
   .equivalentDataProperties [] [u,v], .disjointDataProperties [] [u,v],
   .dataPropertyDomain [] u c, .dataPropertyRange [] u dr,
   .functionalDataProperty [] u, .datatypeDefinition [] u dr, .hasKey [] c [p] [u],
   .sameIndividual [] [a,b], .differentIndividuals [] [a,b], .classAssertion [] c a,
   .objectPropertyAssertion [] p a b, .negativeObjectPropertyAssertion [] p a b,
   .dataPropertyAssertion [] u a tagged, .negativeDataPropertyAssertion [] u a tagged,
   .annotationAssertion [] u a (.lit tagged), .subAnnotationPropertyOf [] u v,
   .annotationPropertyDomain [] u v, .annotationPropertyRange [] u v]

example : sameAxiom (.declaration [] .cls u) (.declaration [] .cls u) = true := by decide +kernel

end L4Factoidal.OWL.Struct.Structural.AxiomComparisonTests
