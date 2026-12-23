import L4Factoidal.OWL.RdfBased.OntologyModel
import L4Factoidal.OWL.RdfBased.ConsistencyReduction

/-! The RDF graph shapes of WebOnt-backwardCompatibleWith-001 and
-002 and WebOnt-imports-012 in third_party/testing/owl/type-consistency.rdf.
RDF/XML parsing and import resolution are outside these checks. -/
namespace L4Factoidal.OWL.RdfBased.OntologyModelCheck.Tests
open L4Factoidal.RDF RL VocabularyTables

private def previous : WfIri := ⟨"http://www.example.org/",rfl⟩
private def current : WfIri := ⟨"http://example.org/",rfl⟩
private def base : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/consistent012",rfl⟩
private def declaration (s : Subject) : Triple := ⟨s,rdfType,.iri owlOntology⟩

private def implicitSubject : List Triple :=
  [⟨.bnode "v",owlBackwardCompatibleWith,.iri previous⟩,declaration (.iri previous)]
private def explicitSubject : List Triple := declaration (.bnode "v") :: implicitSubject
private def selfImport : List Triple :=
  [declaration (.iri current),⟨.iri current,owlImports,.iri base⟩,declaration (.iri base)]

#guard check explicitSubject
#guard check implicitSubject
#guard check selfImport
#guard check (selfImport.reverse ++ selfImport)
#guard check [⟨.bnode "v",owlPriorVersion,.bnode "u"⟩,
  ⟨.bnode "u",owlIncompatibleWith,.bnode "v"⟩,⟨.bnode "v",owlVersionIRI,.iri current⟩]

-- The search accepts only ontology links and declarations, with
-- syntactically admitted names and resource objects. Failure gives
-- no inconsistency conclusion.
#guard !check []
#guard !check [declaration (.iri current)]
#guard !check (⟨.bnode "v",rdfType,.iri owlNothing⟩ :: explicitSubject)
#guard !check (⟨.bnode "v",owlSameAs,.iri previous⟩ :: implicitSubject)
#guard !check [⟨.iri current,owlImports,.iri ⟨"urn:bad name",rfl⟩⟩]
#guard !check [⟨.iri current,owlImports,.literal (Literal.string "v")⟩]
#guard !check [⟨.iri current,owlImports,.tripleTerm (.iri current) owlImports (.iri base)⟩]

theorem invariant (xs : List Triple) : check (xs.reverse ++ xs) = check xs :=
  check_congr fun _ => by simp

open SharedRestrictionCheck (graph2004)
open JointDatatypes (rdf)

/-- All three projected graphs have full joint models separately at
the same external parameters. -/
theorem inhabited {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 explicitSubject (by decide +kernel)) ∧
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 implicitSubject (by decide +kernel)) ∧
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 selfImport (by decide +kernel)) :=
  ⟨consistent pair tag r multiple _ (by decide +kernel),
   consistent pair tag r multiple _ (by decide +kernel),
   consistent pair tag r multiple _ (by decide +kernel)⟩

open Conformance

/-- A model of the graph with an imports edge rules out entailment
of the inconsistent target. With the target itself as premise the
opposite answer is required for a definite response. -/
theorem reduction {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    let D := rdf o AliasJoint.admitted tag r
    let target := (· = Rdf2004.inconsistentTarget)
    let gs := (· = graph2004 selfImport (by decide +kernel))
    Answer.meetsMust (Rdf2004.Entails D multiple gs target) none (.definite false) ∧
    Answer.meetsMust (Rdf2004.Entails D multiple target target) none (.definite true) := by
  intro D target gs
  have bad := Rdf2004.target_inconsistent D multiple
  exact ⟨(Rdf2004.reduced_expected_iff (t := .consistency) (gs := gs) (hs := target) rfl bad).mp
      (inhabited pair tag r multiple).2.2,
    (Rdf2004.reduced_expected_iff (t := .inconsistency) (gs := target) (hs := target) rfl bad).mp
      bad⟩

#print axioms reduction
#print axioms invariant
#print axioms inhabited
end L4Factoidal.OWL.RdfBased.OntologyModelCheck.Tests
