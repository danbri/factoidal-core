import L4Factoidal.OWL.StringDisjointCheck

/-! Controls for disjointness from distinct required strings and a
bound of one. A failed search leaves entailment open. -/
namespace L4Factoidal.OWL.StringDisjointCheck.Tests
open L4Factoidal.RDF Struct DS.Strings

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def a := ClassExpr.cls ⟨"urn:A",rfl⟩
private def b := ClassExpr.cls ⟨"urn:B",rfl⟩
private def c := ClassExpr.cls ⟨"urn:C",rfl⟩
private def parent := ClassExpr.cls ⟨"urn:parent",rfl⟩
private def note := Annotation.mk [] p (.iri q)
private def sub := Axiom.subClassOf []
private def named (d : ClassExpr) (l : WfLiteral) := sub d (.dataHasValue p l)
private def bound := sub parent (.dataExactCard 1 p none)
private def upper := sub parent (.dataMaxCard 1 p none)
private def fn := Axiom.functionalDataProperty [] p
private def separate := Axiom.disjointClasses []
private def ab := separate [a,b]
private def abc := separate [a,b,c]
private def red := named a (Literal.string "red")
private def blue := named b (plain "blue")
private def green := named c (Literal.string "green")
private def values := [red,blue,green]
private def common := [sub a parent,sub b parent,sub c parent]
private def base := bound :: common ++ values

-- Every distinct pair needs a separating property and a suitable bound.
#guard check base [ab, separate [b,c], separate [c,a]]
#guard check base [abc]
#guard check (base.reverse ++ base) [abc, separate [c,b,c,a], abc]
#guard check (upper :: common ++ values) [abc,.declaration [] .dataProperty p]
#guard check [red,blue,upper,sub a parent] [ab]
#guard check [red,blue,upper,sub b parent] [ab]
#guard check [red,blue,.subClassOf [note] a (.dataMaxCard 1 p none)]
  [.disjointClasses [note] [b,a]]
#guard check (fn :: values) [abc]
#guard !check [bound,red,blue] [ab]
#guard !check (common ++ values) [ab]
#guard !check (bound :: sub parent a :: values) [ab]
#guard !check (bound :: sub a parent :: values) [abc]
#guard !check (fn :: red :: blue :: []) [abc]
#guard !check [fn,red,blue,named c (plain "red")] [abc]
#guard !check base [abc,sub a b]

-- Matching a property, its orientation as a subclass requirement and
-- the scope of its cardinality bound are all necessary.
#guard !check [fn,red,sub b (.dataHasValue q (plain "blue"))] [ab]
#guard !check [red,blue,.functionalDataProperty [] q] [ab]
#guard !check [red,blue,sub a (.dataExactCard 1 q none)] [ab]
#guard !check [red,blue,sub a (.dataMaxCard 2 p none)] [ab]
#guard !check [red,blue,sub a (.dataMinCard 1 p none)] [ab]
#guard !check [red,blue,sub a (.dataMaxCard 1 p (some (.datatype xsdInteger)))] [ab]
#guard !check [red,fn,sub (.dataHasValue p (plain "blue")) b] [ab]

-- Literal spelling and class names alone cannot prove inequality.
-- Preserve case, spaces and any at signs within the string value.
#guard check [fn,red,named b (plain "Red")] [ab]
#guard check [fn,red,named b (plain "red ")] [ab]
#guard check [fn,red,named b (plain "red@")] [ab]
#guard !check [fn,red,named b (plain "red")] [ab]
#guard !check [fn,red,named b (Literal.string "red")] [ab]
#guard !check [fn,named a (plain "red@"),named b (Literal.string "red@")] [ab]
#guard !check [fn,named a (plain ""),named b (Literal.string "")] [ab]
#guard !check [fn,red,named b (tagged "blue" "en")] [ab]
#guard !check [fn,red,named b (typed "blue")] [ab]
#guard !check [fn,red,named b (plain "\u0000")] [ab]

end L4Factoidal.OWL.StringDisjointCheck.Tests
