/-
OWL 2 Mapping to RDF Graphs, second edition, §3.2.5, final five
rows of Table 16. https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

The input predicate states where AP is defined. Table 9 maps a
declared annotation property IRI to itself. These rows supply the
unannotated body. Table 17 may associate annotations to the same
body before the unannotated matching phase.
-/
import L4Factoidal.OWL.MappingVocabulary
import L4Factoidal.OWL.StructuralSpec

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

def owlDeprecatedClass : WfIri := ⟨"http://www.w3.org/2002/07/owl#DeprecatedClass", rfl⟩
def owlDeprecatedProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#DeprecatedProperty", rfl⟩

/-- Both OWL 1 markers generate this annotation, with the specified
lexical form even though xsd:boolean also accepts "1". -/
def deprecatedAxiom (x : WfIri) : Axiom :=
  .annotationAssertion [] owlDeprecated (.named x)
    (.lit ⟨⟨"true", xsdBoolean, none, none⟩, rfl⟩)

/-- All five patterns require IRIs in both endpoint positions.
The domain and range targets have no annotation property side condition. -/
inductive AnnotationPropertyAxiom (ap : WfIri → Prop) : Triple → Axiom → Prop
  | deprecatedClass (x : WfIri) :
      AnnotationPropertyAxiom ap ⟨.iri x, rdfType, .iri owlDeprecatedClass⟩ (deprecatedAxiom x)
  | deprecatedProperty (x : WfIri) :
      AnnotationPropertyAxiom ap ⟨.iri x, rdfType, .iri owlDeprecatedProperty⟩ (deprecatedAxiom x)
  | subProperty {x y : WfIri} (hx : ap x) (hy : ap y) :
      AnnotationPropertyAxiom ap ⟨.iri x, rdfsSubPropertyOf, .iri y⟩
        (.subAnnotationPropertyOf [] x y)
  | domain {x y : WfIri} (hx : ap x) :
      AnnotationPropertyAxiom ap ⟨.iri x, rdfsDomain, .iri y⟩ (.annotationPropertyDomain [] x y)
  | range {x y : WfIri} (hx : ap x) :
      AnnotationPropertyAxiom ap ⟨.iri x, rdfsRange, .iri y⟩ (.annotationPropertyRange [] x y)

theorem AnnotationPropertyAxiom.unique {ap : WfIri → Prop} {t : Triple} {a b : Axiom}
    (ha : AnnotationPropertyAxiom ap t a) (hb : AnnotationPropertyAxiom ap t b) : a = b := by
  generalize e : t = u at hb
  cases ha <;> cases hb <;> simp +decide only [Triple.mk.injEq, Subject.iri.injEq,
    Term.iri.injEq, and_true, true_and, and_false, false_and] at e <;> grind

#print axioms AnnotationPropertyAxiom.unique

end L4Factoidal.OWL.Mapping
