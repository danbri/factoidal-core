/-
Controls for scope evidence accumulated across one written axiom set.
The same RDF literal in a logical assertion and an annotation can have
different consequences for Direct Semantics.
-/
import L4Factoidal.OWL.JointScopeRefusal

namespace L4Factoidal.OWL.JointScope.RefusalTests
open L4Factoidal.RDF Struct DS RdfBased.JointDatatypes

private def p : WfIri := ⟨"urn:scope:p",rfl⟩
private def a := Individual.named p
private def xml (s : String) : WfLiteral := ⟨⟨s,rdfXMLLiteral,none,none⟩,rfl⟩
private def bad := xml "<a\nx=\"y\"></a>"
private def assertion := Axiom.dataPropertyAssertion [] p a bad
private def negative := Axiom.negativeDataPropertyAssertion [] p a bad
private def note := Axiom.annotationAssertion [] p a (.lit bad)
private def nested : Axiom :=
  .hasKey [] (.intersection [.dataHasValue p (⟨⟨"a",rdfLangString,some "en",none⟩,rfl⟩),
    .complement (.dataAllValuesFrom [p] (.oneOf [xml "<a></a>"]))]) [] [p]
private def pattern := Axiom.dataPropertyRange [] p
  (.restriction xsdString [(Pattern.iri,Literal.string "a(b|c)")])
private def doc : Struct.Ontology := {axioms := [pattern,nested,note,nested]}

#guard requirements doc = [.patterns,.langtag "en",.xml "<a></a>"]
#guard rejectedXml doc = []
#guard rejectedXml {axioms := [assertion,note,negative,assertion]} = [bad.val.lexicalForm]
#guard rejectedXml {axioms := [negative]} = [bad.val.lexicalForm]
#guard rejectedXml {axioms := [note]} = []
#guard requirements {axioms := [note]} = []
#guard requirements {axioms := [assertion]} = [.xml bad.val.lexicalForm]
#guard requirements {axioms := [.dataPropertyRange [] p (.restriction p [])]} = [.unsupported]

variable (o : Options)

set_option maxHeartbeats 2000000 in
theorem conditional (hp : Supports o.patterns) (en : o.tags.langtag "en")
    (hx : o.xml.lexical "<a></a>") : StructuralCheck.InScope (vocab o) doc := by
  apply scope o
  have list : requirements doc = [.patterns,.langtag "en",.xml "<a></a>"] := by decide +kernel
  simp [list,Met,Requirement.Holds,hp,en,hx]

theorem outside_example (law : XmlLiteral.CanonicalStart o.xml) (v : Vocabulary (direct o)) :
    ¬ StructuralCheck.InScope v {axioms := [note,negative]} :=
  outside o law v (s := bad.val.lexicalForm) (by decide +kernel)

theorem presentation (d : Struct.Ontology) :
    let e := {d with axioms := d.axioms.reverse ++ d.axioms}
    (Met o (requirements d) ↔ Met o (requirements e)) ∧
    ∀ s, s ∈ rejectedXml d ↔ s ∈ rejectedXml e := by
  intro e
  have same : ∀ a, a ∈ d.axioms ↔ a ∈ e.axioms := by simp [e]
  exact ⟨forall_congr' fun r => imp_congr_left (requirements_congr same r),rejected_congr same⟩

#print axioms conditional
#print axioms outside_example
#print axioms presentation
end L4Factoidal.OWL.JointScope.RefusalTests
