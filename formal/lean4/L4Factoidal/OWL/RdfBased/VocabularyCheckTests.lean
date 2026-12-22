/-
Universal vocabulary consequences and premise-assisted derivations.
A rejected candidate leaves the corresponding entailment open.
-/
import L4Factoidal.OWL.RdfBased.VocabularyCheck

namespace L4Factoidal.OWL.RdfBased.VocabularyCheck.Tests
open L4Factoidal.RDF RL VocabularyTables

private def typed (k : WfIri) (names : List WfIri) : List Triple :=
  names.map fun u => ⟨.iri u,rdfType,.iri k⟩

private def versioning := [owlPriorVersion,owlBackwardCompatibleWith,owlIncompatibleWith]
private def annotations := versioning ++
  [owlVersionInfo,owlDeprecated,rdfsLabel,rdfsComment,rdfsSeeAlso,rdfsIsDefinedBy]
private def ontology := versioning ++ [owlImports,owlVersionIRI]

#guard check (typed owlAnnotationProperty annotations ++ typed owlOntologyProperty ontology)
#guard !check (typed owlAnnotationProperty [owlImports])
#guard !check (typed owlOntologyProperty [rdfsLabel])
#guard check (typed rdfsDatatype datatypeNames)
#guard check (typed owlDatatypeProperty facetNames)
#guard !check (typed rdfsDatatype [⟨"urn:test:fresh",rfl⟩])

-- The same witness must satisfy all three statements, as in WebOnt-Nothing-002.
private def emptyGoal : List Triple :=
  [⟨.bnode "z",rdfType,.iri owlClass⟩,⟨.bnode "z",owlOneOf,.iri rdfNil⟩,
   ⟨.bnode "z",owlEquivalentClass,.iri owlNothing⟩]
private def intersection : Triple := ⟨.bnode "z",owlIntersectionOf,.iri rdfNil⟩

#guard check emptyGoal
#guard check (emptyGoal.reverse ++ emptyGoal)
#guard check [intersection]
#guard !check (intersection :: emptyGoal)
#guard !check [⟨.bnode "z",owlOneOf,.iri owlNothing⟩]
#guard !check [⟨.bnode "z",owlOneOf,.literal (Literal.string "")⟩]

-- WebOnt-I5.8-011 includes an anonymous ontology in both graphs.
private def header : Triple := ⟨.bnode "g",rdfType,.iri owlOntology⟩
private def declarations := typed rdfsDatatype [xsdInteger,xsdString]
private def goal := header :: declarations

#guard check declarations
#guard !check goal
#guard fromPremise [] emptyGoal
#guard fromPremise [header] goal
#guard fromPremise [header,header] (goal.reverse ++ goal)
#guard !fromPremise [] goal
#guard !fromPremise [header] (intersection :: goal)

#print axioms sound
#print axioms fromPremise_sound
end L4Factoidal.OWL.RdfBased.VocabularyCheck.Tests
