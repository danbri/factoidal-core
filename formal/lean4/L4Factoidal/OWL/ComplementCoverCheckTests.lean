/-
Controls for the complement cover check.
-/
import L4Factoidal.OWL.ComplementCoverCheck

namespace L4Factoidal.OWL.ComplementCoverCheckTests
open L4Factoidal.RDF Struct ComplementCoverCheck

private def a : ClassExpr := .cls ⟨"urn:a",rfl⟩
private def b : ClassExpr := .cls ⟨"urn:b",rfl⟩
private def c : ClassExpr := .cls ⟨"urn:c",rfl⟩
private def f : ClassExpr := .cls ⟨"urn:f",rfl⟩
private def g : ClassExpr := .cls ⟨"urn:g",rfl⟩
private def h : ClassExpr := .cls ⟨"urn:h",rfl⟩
private def d : WfIri := ⟨"urn:d",rfl⟩
private def e : WfIri := ⟨"urn:e",rfl⟩
private def p : ObjPropExpr := .prop ⟨"urn:p",rfl⟩
private def q : ObjPropExpr := .prop ⟨"urn:q",rfl⟩
private def equiv (u v : ClassExpr) := Axiom.equivalentClasses [] [u,v]
private def sub := Axiom.subClassOf []
private def fact (u : ClassExpr) := Axiom.classAssertion [] u (.anon "root")

-- The three pairwise intersections are empty. Their complements
-- therefore cover the entire domain, including anonymous individuals.
private def emptyPairs :=
  [sub a (.complement (.union [b,c])),sub b (.complement c)]
private def encodings :=
  [equiv f (.maxCard 0 p none),equiv (.minCard 1 p none) (.intersection [a,b]),
   equiv g (.dataMinCard 1 d none),equiv (.dataExactCard 0 d none) (.intersection [a,c]),
   equiv h (.exactCard 0 q none),equiv (.minCard 1 q none) (.intersection [b,c])]
private def allThree := ClassExpr.intersection [f,g,h]
private def fails := fact (.dataExactCard 0 e none)
private def law := equiv allThree (.dataMinCard 1 e none)
private def three := fails :: law :: encodings ++ emptyPairs
#guard check three
#guard check three.reverse
#guard check (three ++ three)
#guard !check three.dropLast
#guard !check three.tail
#guard !check (fact (.dataMinCard 1 e none) :: three.tail)

-- A family of named aliases, with object and data restrictions used
-- for *both* levels of the contradiction. The IRIs carry no polarity.
private def fa : ClassExpr := .cls ⟨"urn:fa",rfl⟩
private def ga : ClassExpr := .cls ⟨"urn:ga",rfl⟩
private def ha : ClassExpr := .cls ⟨"urn:ha",rfl⟩
private def zero : ClassExpr := .cls ⟨"urn:zero",rfl⟩
private def several : ClassExpr := .cls ⟨"urn:several",rfl⟩
private def t : ClassExpr := .cls ⟨"urn:t",rfl⟩
private def u : ClassExpr := .cls ⟨"urn:u",rfl⟩
private def w : ClassExpr := .cls ⟨"urn:w",rfl⟩
private def r : ObjPropExpr := .prop ⟨"urn:r",rfl⟩
private def k : WfIri := ⟨"urn:k",rfl⟩
private def full :=
  [fact zero,equiv zero (.dataExactCard 0 e none),equiv several (.dataMinCard 1 e none),
   equiv several allThree,equiv f (.maxCard 0 p none),
   equiv fa (.minCard 1 p none),equiv fa (.intersection [a,b]),
   equiv g (.dataMinCard 1 d none),equiv ga (.dataExactCard 0 d none),
   equiv ga (.intersection [a,c]),equiv h (.exactCard 0 q none),
   equiv ha (.minCard 1 q none),equiv ha (.intersection [b,c]),
   sub a w,equiv w (.intersection [t,u]),equiv t (.dataExactCard 0 k none),
   equiv b (.dataMinCard 1 k none),equiv c (.minCard 1 r none),
   equiv u (.exactCard 0 r none),sub b u]
#guard check full
#guard check full.reverse
#guard !check full.dropLast

-- The restriction tested for emptiness must count the same qualified
-- successors. Reversing an implication can also invalidate the proof.
private def qualified (z : Option ClassExpr) :=
  [sub (.intersection [f,g]) (.cls DS.nothing),sub (.minCard 3 p (some a)) f,
   sub (.maxCard 2 p z) (.cls DS.nothing),equiv g (.complement (.cls DS.nothing))]
#guard check (qualified (some a))
#guard !check (qualified (some b))
#guard !check (qualified none)
#guard !check [sub (.intersection [f,g]) (.cls DS.nothing),sub f (.minCard 3 p (some a)),
   sub (.maxCard 2 p (some a)) (.cls DS.nothing),equiv g (.complement (.cls DS.nothing))]

end L4Factoidal.OWL.ComplementCoverCheckTests
