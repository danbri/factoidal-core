/-
OWL 2 Structural Specification §§5.7 and 10. Logical scope alone
leaves open the lexical obligations of annotations on each source.
-/
import L4Factoidal.OWL.JointAnnotationScope

namespace L4Factoidal.OWL.JointAnnotationScope.Tests
open Struct Struct.Structural Struct.DL L4Factoidal.RDF RdfBased.JointDatatypes

private def label : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#label",rfl⟩
private def name : WfIri := ⟨"urn:example:sample",rfl⟩
private def integer (s : String) : WfLiteral := ⟨⟨s,xsdInteger,none,none⟩,rfl⟩
private def directed : WfLiteral := ⟨⟨"a",rdfDirLangString,some "en",some .ltr⟩,rfl⟩
private def tagged : WfLiteral := ⟨⟨"vin",rdfLangString,some "fr",none⟩,rfl⟩
private def xml : WfLiteral := ⟨⟨"<a></a>",rdfXMLLiteral,none,none⟩,rfl⟩

private def nested (p : WfIri) (l : WfLiteral) : Annotation :=
  .mk [.mk [.mk [] p (.lit l)] label (.anon "a")] label (.iri name)
private def metadata (l : WfLiteral) : Ontology :=
  {annotations := [nested label l]}
private def attached (l : WfLiteral) : Ontology :=
  {axioms := [.declaration [nested label l] .cls name]}
private def assertionDoc (l : WfLiteral) : Ontology :=
  {axioms := [.annotationAssertion [] label (.named name) (.lit l)]}

-- The axiom closure of an ontology carrying only metadata is empty.
#guard (requirements {}).isEmpty
#guard (requirements (metadata (integer "+01"))).isEmpty
#guard (requirements (attached (integer "-01"))).isEmpty
#guard (requirements (assertionDoc (Literal.string "text"))).isEmpty
#guard requirements (metadata (integer "1.0")) == [.unsupported]
#guard requirements (attached (integer "1.0")) == [.unsupported]
#guard requirements (assertionDoc (integer "1.0")) == [.unsupported]
#guard requirements (metadata directed) == [.unsupported]
#guard requirements (attached directed) == [.unsupported]
#guard requirements (assertionDoc directed) == [.unsupported]
#guard JointScope.check (metadata directed)
#guard JointScope.check (attached (integer "1.0"))
#guard JointScope.check (assertionDoc directed)

-- The three positions can supply separate external obligations.
#guard requirements (metadata tagged) == [.langtag "fr"]
#guard requirements (attached xml) == [.xml "<a></a>"]
#guard requirements (assertionDoc tagged) == [.langtag "fr"]
private def annotated : Ontology := {
  annotations := [nested label tagged]
  axioms := [.annotationAssertion [nested label xml] label (.named name) (.lit tagged)] }
#guard JointScope.check annotated
#guard (requirements annotated).length == 2
#guard (requirements annotated).contains (.langtag "fr")
#guard (requirements annotated).contains (.xml "<a></a>")

-- The structural report checks ontology property names separately.
-- An axiom annotation is checked including every nested property.
private def reserved := nested DS.thing (Literal.string "label")
#guard (requirements {annotations := [reserved]}).isEmpty
#guard !VocabularyCheck.annotationProperties {annotations := [reserved]}
#guard requirements {axioms := [.declaration [reserved] .cls name]} == [.unsupported]

private def conditional : Ontology := {
  annotations := [nested label tagged]
  axioms := (assertionDoc xml).axioms }

theorem conditional_sound (o : Options) (fr : o.tags.langtag "fr")
    (xmlOk : o.xml.lexical "<a></a>") :
    (∀ a, conditional.written.annotations a → AnnotationValues (direct o) (annotationId a)) ∧
    (∀ a, conditional.written.axioms a → AxiomAnnotations (direct o) (axiomId a)) := by
  apply sound o
  rw [show requirements conditional = [.langtag "fr",.xml "<a></a>"] by
      simp only [requirements,conditional,assertionDoc,List.flatMap_cons,List.flatMap_nil,nested,
        tree,List.append_nil,axiomNeeds,assertion]
      decide +kernel]
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact fr
  · exact xmlOk

theorem presentation (d : Ontology) (r : JointScope.Requirement) :
    r ∈ requirements {d with
      annotations := d.annotations.reverse ++ d.annotations
      axioms := d.axioms.reverse ++ d.axioms} ↔ r ∈ requirements d :=
  requirements_congr (by simp [Ontology.written]) (by simp [Ontology.written]) r

#print axioms conditional_sound
#print axioms presentation
end L4Factoidal.OWL.JointAnnotationScope.Tests
