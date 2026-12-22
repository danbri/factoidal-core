/-
Logical scope of mapped Direct Semantics questions. Failures of
sufficient tests below do not imply exclusion from OWL 2 DL.
-/
import L4Factoidal.OWL.JointScope

namespace L4Factoidal.OWL.JointScope.Tests
open L4Factoidal.RDF Struct DS.Floating RdfBased.JointDatatypes

private def p : WfIri := ⟨"urn:scope:p",rfl⟩
private def q : WfIri := ⟨"urn:scope:q",rfl⟩
private def a : Individual := .named ⟨"urn:scope:a",rfl⟩
private def single (s : String) : WfLiteral := ⟨⟨s,Format.single.iri,none,none⟩,rfl⟩
private def integer (s : String) : WfLiteral := ⟨⟨s,xsdInteger,none,none⟩,rfl⟩
private def xml : WfLiteral := ⟨⟨"<a></a>",rdfXMLLiteral,none,none⟩,rfl⟩
private def hi := DS.Numeric.maxExclusive
private def lo := DS.Numeric.minExclusive

-- Datatype-Float-Discrete-001 uses legal facet arguments even though
-- no single precision value belongs to this open interval.
private def gap : DataRange := .restriction Format.single.iri
  [(lo,single "0.0"),(hi,single "1.401298464324817e-45")]
private def someData (ps : List WfIri) (d : DataRange) : Struct.Ontology :=
  { axioms := [.classAssertion [] (.dataSomeValuesFrom ps d) a] }

#guard check (someData [p] gap)
#guard !check (someData [] gap)
#guard !check (someData [p,q] gap)
#guard !check (someData [p] (.restriction Format.single.iri [(lo,single "+NaN")]))
#guard !check (someData [p] (.restriction Format.single.iri [(p,single "1.0")]))
#guard !check (someData [p] (.restriction Format.single.iri [(hi,integer "1")]))
#guard !check (someData [p] (.restriction p []))

-- Arbitrary names in a datatype definition are different from names
-- which a restriction requires to belong to the map.
#guard check {axioms := [.datatypeDefinition [] q (.datatype xsdInteger)]}
#guard check {axioms := [.dataPropertyRange [] p
  (.restriction xsdInteger [(lo,integer "-01"),(hi,integer "5")])]}
#guard !check {axioms := [.dataPropertyRange [] p (.restriction xsdString
  [(lo,Literal.string "z")])]}
#guard !check {axioms := [.negativeDataPropertyAssertion [] p a (integer "1.0")]}

private def nested (l : WfLiteral) : Struct.Ontology :=
  let r := DataRange.union [.datatype xsdInteger,.complement (.oneOf [l])]
  let c := ClassExpr.maxCard 1 (.inverse q)
    (some (.intersection [.dataExactCard 1 p (some r),.dataHasValue p (integer "3")]))
  { axioms := [.subClassOf [] (.cls DS.thing) (.complement c),.hasKey [] c [] [p]] }

#guard check (nested (integer "+001"))
#guard !check (nested (integer "1.0"))
#guard !check (nested xml)
#guard !check (nested ⟨⟨"a",rdfDirLangString,some "en",some .ltr⟩,rfl⟩)
#guard !check (nested ⟨⟨"a",rdfLangString,some "en" ,none⟩,rfl⟩)
#guard check (nested (Literal.string "hello"))
#guard check (nested ⟨⟨"x@",DS.rdfPlainLiteral,none,none⟩,rfl⟩)

-- Logical scope has no opinion about forms in annotations or imports.
#guard check {imports := [q], axioms := [.annotationAssertion [] p a (.lit xml)]}
#guard !check {axioms := [.dataPropertyAssertion [] p a xml]}

theorem reordered (doc : Struct.Ontology) :
    check {doc with axioms := doc.axioms.reverse ++ doc.axioms} = check doc :=
  check_congr (by simp)

theorem example_scope (o : Options) :
    StructuralCheck.InScope (DL.allNames (direct o)) (nested (Literal.string "x")) :=
  sound o (by decide +kernel)

#print axioms reordered
#print axioms example_scope
end L4Factoidal.OWL.JointScope.Tests
