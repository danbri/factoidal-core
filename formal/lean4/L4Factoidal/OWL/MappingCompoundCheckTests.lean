import L4Factoidal.OWL.MappingCompoundCheck
import L4Factoidal.OWL.MappingDeclarationCheck

/-! Finite controls for OWL 2 Mapping §3.2.5 Tables 16 and 18. -/
namespace L4Factoidal.OWL.Mapping.Match.CompoundTests
open L4Factoidal.RDF Struct

private def c : WfIri := ⟨"urn:class:C", rfl⟩
private def d : WfIri := ⟨"urn:class:D", rfl⟩
private def p : WfIri := ⟨"urn:op:p", rfl⟩
private def q : WfIri := ⟨"urn:op:q", rfl⟩
private def i : WfIri := ⟨"urn:data:i", rfl⟩
private def j : WfIri := ⟨"urn:data:j", rfl⟩
private def a : Assignments :=
  let init := initialMaps [] [(.cls,c),(.cls,d),(.objectProperty,p),(.objectProperty,q),
    (.dataProperty,i),(.dataProperty,j)]
  { init with
    OPE := fun x => if x == .bnode "inv" then some (.inverse q) else init.OPE x
    CE := fun x => if x == .bnode "C" then some (.complement (.cls d)) else init.CE x }

private def cell (b : BNodeId) (v next : Term) : List Triple :=
  [⟨.bnode b,rdfFirst,v⟩,⟨.bnode b,rdfRest,next⟩]
private def one (x : Term) := cell "u" x (.iri rdfNil)
private def two (x y : Term) := cell "u" x (.bnode "v") ++ cell "v" y (.iri rdfNil)
private def main (x pred : WfIri) : Triple := ⟨.iri x,pred,.bnode "u"⟩
private def carrier (ty : WfIri) := typeTriple (.bnode "n") ty
private def members (xs : List Triple) (pred := owlMembers) : List Triple :=
  ⟨.bnode "n",pred,.bnode "u"⟩ :: xs

-- Duplicate, permute and add unrelated triples. Positive cases check the
-- exact returned footprint independently of the axiom constructor.
private def input (t : Triple) (xs : List Triple) : List Triple :=
  t :: ⟨.iri c,rdfsLabel,.literal (Literal.string "unrelated")⟩ :: xs.reverse ++ xs

private def row (t : Triple) (xs : List Triple) : Option Axiom := do
  let ⟨body,side⟩ ← compound a (input t xs) t
  guard (side.val == xs)
  return body

private def classes := two (.iri d) (.iri c)
private def objects := two (.iri p) (.bnode "inv")
#guard match row (carrier owlAllDisjointClasses) (members classes) with
  | some (.disjointClasses [] [.cls x,.cls y]) => x == d && y == c
  | _ => false
#guard match row (main c owlDisjointUnionOf) classes with
  | some (.disjointUnion [] z [.cls x,.cls y]) => z == c && x == d && y == c
  | _ => false
#guard match row (main q owlPropertyChainAxiom) objects with
  | some (.subObjectPropertyOf [] (.chain [.prop x,.inverse y]) (.prop z)) =>
    x == p && y == q && z == q
  | _ => false
#guard match row (carrier owlAllDisjointProperties) (members objects) with
  | some (.disjointObjectProperties [] [.prop x,.inverse y]) => x == p && y == q
  | _ => false
#guard match row (carrier owlAllDisjointProperties) (members (two (.iri j) (.iri i))) with
  | some (.disjointDataProperties [] [x,y]) => x == j && y == i
  | _ => false
private def interleaved :=
  cell "u" (.iri j) (.bnode "v") ++ cell "v" (.iri p) (.bnode "w") ++
  cell "w" (.iri i) (.bnode "x") ++ cell "x" (.bnode "inv") (.bnode "y") ++
  cell "y" (.iri j) (.iri rdfNil)
#guard match row (main c owlHasKey) interleaved with
  | some (.hasKey [] (.cls z) [.prop r,.inverse s] [x,y,t]) =>
    z == c && r == p && s == q && x == j && y == i && t == j
  | _ => false
#guard [owlMembers,owlDistinctMembers].all fun pred =>
  match row (carrier owlAllDifferent) (members (two (.iri c) (.bnode "b")) pred) with
  | some (.differentIndividuals [] [.named x,.anon "b"]) => x == c
  | _ => false

private def neg := carrier owlNegativePropertyAssertion
private def assertion (prop target : WfIri) (v : Term) : List Triple :=
  [⟨.bnode "n",owlSourceIndividual,.bnode "s"⟩,⟨.bnode "n",owlAssertionProperty,.iri prop⟩,
   ⟨.bnode "n",target,v⟩]
private def lit := Literal.string "v"
private def directional : WfLiteral := ⟨⟨"v",rdfDirLangString,some "en",some .ltr⟩, rfl⟩
#guard match row neg (assertion p owlTargetIndividual (.iri c)) with
  | some (.negativeObjectPropertyAssertion [] (.prop x) (.anon "s") (.named y)) =>
    x == p && y == c
  | _ => false
#guard match row neg (assertion i owlTargetValue (.literal lit)) with
  | some (.negativeDataPropertyAssertion [] x (.anon "s") v) => x == i && v == lit
  | _ => false

-- Wrong roles, missing assignments, unsupported RDF terms and short lists.
#guard (compound a (assertion i owlTargetValue (.literal directional)) neg).isNone
#guard (compound a (assertion i owlTargetIndividual (.iri c)) neg).isNone
#guard (compound a (assertion p owlTargetValue (.literal lit)) neg).isNone
#guard (compound a (assertion p owlTargetIndividual (.literal lit)) neg).isNone
#guard (compound a (members (two (.iri p) (.iri i))) (carrier owlAllDisjointProperties)).isNone
#guard (compound a (members (one (.iri c))) (carrier owlAllDisjointClasses)).isNone
#guard (compound a (members classes) (typeTriple (.iri d) owlAllDisjointClasses)).isNone
#guard (compound a (members (one (.iri c))) (carrier owlAllDifferent)).isNone
#guard (compound a classes ⟨.bnode "C",owlDisjointUnionOf,.bnode "u"⟩).isNone
#guard (compound a (one (.iri p)) (main q owlPropertyChainAxiom)).isNone
#guard (compound a [] ⟨.iri c,owlHasKey,.iri rdfNil⟩).isNone
#guard (compound a (two (.iri p) (.iri d)) (main c owlHasKey)).isNone
#guard (compound a classes (main c owlUnionOf)).isNone

-- Table 18.
private def eqv (pred : WfIri) (h : Term) (xs : List Triple) : Option ClassExpr := do
  let t : Triple := ⟨.iri c,pred,h⟩
  let ⟨.equivalentClasses [] [.cls x,e],side⟩ ← legacy a (input t xs) t | none
  guard (x == c && side.val == xs)
  return e

#guard match eqv owlComplementOf (.bnode "C") [] with
  | some (.complement (.complement (.cls x))) => x == d
  | _ => false
#guard [owlUnionOf,owlIntersectionOf,owlOneOf].all fun pred =>
  match eqv pred (.iri rdfNil) [] with
  | some (.cls x) => x == (if pred == owlIntersectionOf then owlThing else owlNothing)
  | _ => false
#guard [owlUnionOf,owlIntersectionOf].all fun pred =>
  match eqv pred (.bnode "u") (one (.iri d)) with
  | some (.cls x) => x == d
  | _ => false
#guard match eqv owlUnionOf (.bnode "u") classes with
  | some (.union [.cls x,.cls y]) => x == d && y == c
  | _ => false
#guard match eqv owlIntersectionOf (.bnode "u") classes with
  | some (.intersection [.cls x,.cls y]) => x == d && y == c
  | _ => false
#guard match eqv owlOneOf (.bnode "u") (one (.iri d)) with
  | some (.oneOf [.named x]) => x == d
  | _ => false
#guard (legacy a (one (.bnode "C")) (main c owlOneOf)).isNone
#guard (legacy a (one (.iri p)) (main c owlUnionOf)).isNone
#guard (legacy a classes ⟨.bnode "C",owlUnionOf,.bnode "u"⟩).isNone
#guard (legacy a [] ⟨.iri c,owlComplementOf,.literal lit⟩).isNone
#guard (legacy a classes (main c owlDisjointUnionOf)).isNone

end L4Factoidal.OWL.Mapping.Match.CompoundTests
