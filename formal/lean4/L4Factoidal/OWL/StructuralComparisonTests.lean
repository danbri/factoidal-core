/-
Executable controls for OWL 2 Structural Specification §2.1, Figures
6–11, and the language-tag abbreviation of §5.7. The comparison is
defined on all written trees, including those outside OWL 2 DL.
-/
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.Struct.Structural.ComparisonTests
open L4Factoidal.RDF

private def u : WfIri := ⟨"urn:u", rfl⟩
private def v : WfIri := ⟨"urn:v", rfl⟩
private def p : ObjPropExpr := .prop u
private def inv : ObjPropExpr := .inverse u
private def a : Individual := .named u
private def b : Individual := .anon "urn:u"
private def c : ClassExpr := .cls u
private def d : ClassExpr := .cls v

private def lo : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#minInclusive", rfl⟩
private def hi : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#maxInclusive", rfl⟩
private def integer (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def tagged : WfLiteral := ⟨⟨"a@b", rdfLangString, some "en", none⟩, rfl⟩
private def plain (s : String) : WfLiteral := ⟨⟨s, DS.rdfPlainLiteral, none, none⟩, rfl⟩
private def directional (dir : TextDirection) : WfLiteral :=
  ⟨⟨"a@b", rdfDirLangString, some "en", some dir⟩, rfl⟩

private def dr : DataRange := .datatype xsdInteger
private def ds : DataRange := .datatype xsdString
private def small : DataRange := .restriction xsdInteger [(lo, integer "1"), (hi, integer "3")]
private def reordered : DataRange :=
  .restriction xsdInteger [(hi, integer "3"), (lo, integer "1"), (hi, integer "3")]
private def enum : DataRange := .oneOf [tagged, integer "1", tagged]
private def expanded : DataRange := .oneOf [integer "1", plain "a@b@en"]
private def lhs : DataRange := .complement (.union [enum, .intersection [small, dr]])
private def rhs : DataRange :=
  .complement (.union [.intersection [dr, reordered], expanded, expanded])

#guard sameRange dr dr
#guard !sameRange dr ds
#guard sameRange enum expanded
#guard sameRange small reordered
#guard sameRange lhs rhs
#guard sameRange rhs lhs
#guard !sameRange lhs (.complement (.union [enum, .intersection [small, ds]]))
#guard !sameRange (.intersection [dr, ds]) (.intersection [dr, dr])
#guard !sameRange (.intersection [dr, dr]) (.intersection [dr, ds])
#guard !sameRange (.union [dr, ds]) (.union [ds, ds])
#guard !sameRange (.union [dr, .union [ds, small]]) (.union [dr, ds, small])

-- Structural identity retains datatype, lexical spelling, and all facet pairs.
#guard !sameRange (.oneOf [integer "1"]) (.oneOf [integer "+1"])
#guard !sameRange (.oneOf [tagged]) (.oneOf [plain "a@b@EN"])
#guard !sameRange (.oneOf [Literal.string "cat"]) (.oneOf [plain "cat@"])
#guard !sameRange (.oneOf [directional .ltr]) (.oneOf [directional .rtl])
#guard !sameRange (.oneOf [directional .ltr]) (.oneOf [tagged])
#guard !sameRange small (.restriction xsdInteger [(lo, integer "3"), (hi, integer "1")])
#guard !sameRange small (.restriction xsdInteger [(lo, integer "1")])
#guard !sameRange small (.restriction xsdDecimal [(lo, integer "1"), (hi, integer "3")])
#guard !sameRange small (.restriction xsdInteger [(lo, integer "+1"), (hi, integer "3")])

private def left : ClassExpr :=
  .complement (.intersection [c, .union [d, .oneOf [a,b]], c])
private def right : ClassExpr :=
  .complement (.intersection [.union [.oneOf [b,a,b], d], c])

#guard sameClass left right
#guard sameClass right left
#guard !sameClass left (.intersection [.union [.oneOf [b,a,b], d], c])
#guard !sameClass (.oneOf [a]) (.oneOf [b])
#guard !sameClass (.oneOf [a,a]) (.oneOf [b,a])
#guard !sameClass (.oneOf [b,a]) (.oneOf [a,a])
#guard !sameClass (.intersection [c,c]) c
#guard !sameClass (.union [d, c]) (.union [c, c])
#guard !sameClass c d
#guard sameClass (.someValuesFrom p left) (.someValuesFrom p right)
#guard !sameClass (.someValuesFrom p left) (.someValuesFrom inv right)
#guard sameClass (.allValuesFrom inv left) (.allValuesFrom inv right)
#guard !sameClass (.allValuesFrom p left) (.allValuesFrom p c)
#guard sameClass (.hasValue inv a) (.hasValue inv a)
#guard !sameClass (.hasValue p a) (.hasValue p b)
#guard !sameClass (.hasValue p a) (.hasValue inv a)
#guard sameClass (.hasSelf inv) (.hasSelf inv)
#guard !sameClass (.hasSelf inv) (.hasSelf p)

-- Data restriction property lists retain order and multiplicity.
-- The grammar permits lists longer than the arity of a built-in datatype.
#guard sameClass (.dataSomeValuesFrom [u,v] lhs) (.dataSomeValuesFrom [u,v] rhs)
#guard !sameClass (.dataSomeValuesFrom [u,v] lhs) (.dataSomeValuesFrom [v,u] rhs)
#guard !sameClass (.dataSomeValuesFrom [u,u] lhs) (.dataSomeValuesFrom [u] rhs)
#guard !sameClass (.dataSomeValuesFrom [u] dr) (.dataSomeValuesFrom [u] ds)
#guard sameClass (.dataAllValuesFrom [v,u] lhs) (.dataAllValuesFrom [v,u] rhs)
#guard !sameClass (.dataAllValuesFrom [v,u] lhs) (.dataAllValuesFrom [u,v] rhs)
#guard !sameClass (.dataAllValuesFrom [v] lhs) (.dataAllValuesFrom [v,v] rhs)
#guard !sameClass (.dataAllValuesFrom [v] dr) (.dataAllValuesFrom [v] ds)
#guard sameClass (.dataHasValue u tagged) (.dataHasValue u (plain "a@b@en"))
#guard !sameClass (.dataHasValue u tagged) (.dataHasValue v (plain "a@b@en"))
#guard !sameClass (.dataHasValue u (integer "1")) (.dataHasValue u (integer "+1"))

-- Optional fillers, recursive comparison and the property and count labels.
private def objectCards (op : Nat → ObjPropExpr → Option ClassExpr → ClassExpr) : Bool :=
  sameClass (op 0 p none) (op 0 p none) &&
  sameClass (op 3 inv (some left)) (op 3 inv (some right)) &&
  !sameClass (op 0 p none) (op 0 p (some (.cls DS.thing))) &&
  !sameClass (op 0 p (some (.cls DS.thing))) (op 0 p none) &&
  !sameClass (op 3 p (some left)) (op 2 p (some right)) &&
  !sameClass (op 3 p (some left)) (op 3 inv (some right)) &&
  !sameClass (op 3 p (some c)) (op 3 p (some d))

#guard objectCards .minCard
#guard objectCards .maxCard
#guard objectCards .exactCard

private def dataCards (op : Nat → WfIri → Option DataRange → ClassExpr) : Bool :=
  sameClass (op 0 u none) (op 0 u none) &&
  sameClass (op 5 u (some lhs)) (op 5 u (some rhs)) &&
  !sameClass (op 0 u none) (op 0 u (some (.datatype DS.rdfsLiteral))) &&
  !sameClass (op 0 u (some (.datatype DS.rdfsLiteral))) (op 0 u none) &&
  !sameClass (op 5 u (some lhs)) (op 4 u (some rhs)) &&
  !sameClass (op 5 u (some lhs)) (op 5 v (some rhs)) &&
  !sameClass (op 5 u (some dr)) (op 5 u (some ds))

#guard dataCards .dataMinCard
#guard dataCards .dataMaxCard
#guard dataCards .dataExactCard

private def nested (filler : DataRange) : ClassExpr :=
  .exactCard 1 inv (some (.minCard 2 p (some
    (.maxCard 4 inv (some (.dataExactCard 3 u (some filler)))))))

#guard sameClass (nested lhs) (nested rhs)
#guard !sameClass (nested lhs) (nested (.complement (.union [dr, ds])))

-- One tree for each root constructor. Test the diagonal and both orders
-- of every off-diagonal comparison, including similarly shaped roots.
private def separate {α : Type} (eq : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => eq x x && xs.all (fun y => !eq x y && !eq y x) && separate eq xs

#guard separate sameRange
  [dr, .intersection [dr, ds], .union [dr, ds], .complement dr, enum, small]

#guard separate sameClass
  [c, .intersection [c,d], .union [c,d], .complement c, .oneOf [a],
   .someValuesFrom p c, .allValuesFrom p c, .hasValue p a, .hasSelf p,
   .minCard 1 p (some c), .maxCard 1 p (some c), .exactCard 1 p (some c),
   .dataSomeValuesFrom [u] dr, .dataAllValuesFrom [u] dr, .dataHasValue u tagged,
   .dataMinCard 1 u (some dr), .dataMaxCard 1 u (some dr), .dataExactCard 1 u (some dr)]

end L4Factoidal.OWL.Struct.Structural.ComparisonTests
