import L4Factoidal.OWL.DifferentCheck

/-! Named inequalities under Direct Semantics. Each successful control
has a proof via DifferentCheck.sound. Failure has no semantic polarity. -/
namespace L4Factoidal.OWL.DifferentCheck.Tests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:property:p",rfl⟩
private def q : WfIri := ⟨"urn:property:q",rfl⟩
private def a : Individual := .named ⟨"urn:person:a",rfl⟩
private def b : Individual := .named ⟨"urn:person:b",rfl⟩
private def c : Individual := .named ⟨"urn:person:c",rfl⟩
private def x : Individual := .named ⟨"urn:person:x",rfl⟩
private def y : Individual := .named ⟨"urn:person:y",rfl⟩
private def left : ClassExpr := .cls ⟨"urn:class:left",rfl⟩
private def right : ClassExpr := .cls ⟨"urn:class:right",rfl⟩
private def note : Annotation := .mk [] ⟨"urn:annotation",rfl⟩ (.iri p)
private def diff := Axiom.differentIndividuals []
private def fact := Axiom.classAssertion []
private def edge := Axiom.objectPropertyAssertion [] (.prop p)
private def fn := Axiom.objectPropertyCharacteristic [] .functional (.prop p)
private def inv := Axiom.objectPropertyCharacteristic [] .inverseFunctional (.prop p)

-- Symmetry, repeated operands and every pair of an n-ary conclusion.
-- A name spelling alone cannot establish inequality. Neither can a
-- pair of inequalities with a common middle term.
#guard check [diff [a,b]] [diff [b,a]]
#guard check [diff [a,b,c]] [diff [c,b,b,a]]
#guard check [diff [a,c],diff [b,a],diff [b,c]] [diff [c,b,a]]
#guard !check [] [diff [a,b]]
#guard !check [diff [a,b],diff [b,c]] [diff [a,c]]
#guard !check [diff [a,b],diff [b,c]] [diff [a,b,c]]
#guard !check [diff [a,.anon "urn:person:b"]] [diff [a,b]]

-- Different fillers imply different subjects for a functional
-- property. Only inverse functionality gives the converse.
private def forward := [fn,edge a x,edge b y,diff [x,y]]
private def backward := [inv,edge a x,edge b y,diff [b,a]]
#guard check forward [diff [a,b]]
#guard check forward.reverse [diff [b,a]]
#guard check backward [diff [x,y]]
#guard !check [fn,edge a x,edge b y,diff [a,b]] [diff [x,y]]
#guard !check [inv,edge a x,edge b y,diff [x,y]] [diff [a,b]]
#guard !check [fn,edge a x,edge b y] [diff [a,b]]
#guard !check [fn,edge a x,.objectPropertyAssertion [] (.prop q) b y,diff [x,y]] [diff [a,b]]
#guard !check [fn,edge a x,edge b x,diff [x,x]] [diff [a,b]]
#guard check [.objectPropertyCharacteristic [] .functional (.inverse p),
    .objectPropertyAssertion [] (.inverse p) a x,
    .objectPropertyAssertion [] (.inverse p) b y,diff [x,y]] [diff [a,b]]

-- Disjoint classes need distinct structural identities. Intersections
-- compare as sets of operands, including on the assertion side.
private def group := Axiom.disjointClasses []
private def both : ClassExpr := .intersection [left,right]
private def swapped : ClassExpr := .intersection [right,left]
private def outside : ClassExpr := .complement left
#guard check [group [left,right],fact left a,fact right b]
  [fact (.cls DS.thing) a,diff [a,b],fact (.cls DS.thing) b]
#guard check [group [both,outside],fact swapped a,fact outside b] [diff [a,b]]
#guard !check [group [both,swapped],fact both a,fact swapped b] [diff [a,b]]
#guard !check [group [left,right],fact left a,fact left b] [diff [a,b]]
#guard !check [group [left,right],fact left a] [diff [a,b]]
#guard check (forward ++ [fact left a, fact right c, group [left,right],diff [b,c]])
  [diff [a,b,c],.declaration [] .objectProperty p,.annotationAssertion [] q a (.iri p),
   .objectPropertyAssertion [note] (.prop p) b y,fact left a]
#guard !check forward [diff [a,b],edge y b]
#guard !check forward [diff [a,b],fact left a]
#guard !check forward [diff [a,b],.sameIndividual [] [a,b]]

theorem functional_example {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D) :
    DS.Entails v (fun t => t ∈ forward) (fun t => t ∈ [diff [b,a]]) :=
  sound v (by decide +kernel)

#print axioms functional_example
end L4Factoidal.OWL.DifferentCheck.Tests
