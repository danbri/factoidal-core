/-
Tests of the paired expectations in the pinned OWL 2 catalogue.
The consistency and entailment tasks must use the same parameters.
These tests say nothing about OWL 2 Direct Semantics.
-/
import L4Factoidal.OWL.RdfBased.FirstOmissionCheck
import L4Factoidal.OWL.RdfBased.ComprehensionTests
import L4Factoidal.OWL.RdfBased.ComprehensionPairTests
import L4Factoidal.OWL.RdfBased.ComprehensionDeMorganTests

namespace L4Factoidal.OWL.RdfBased.FirstOmission.Tests
open L4Factoidal.RDF Spec2004 RL
open Comprehension.Tests (premise conclusion classIRI)

variable {A : Type} {D : Rdf2004.Specification A}

private def need : Triple := ⟨.bnode "cell",rdfFirst,.iri owlThing⟩
private def ordinary : Triple := ⟨.iri owlThing,rdfType,.iri owlClass⟩

#guard check [ordinary] [need]
#guard check [ordinary,ordinary] [need,need]
#guard !check [ordinary] []
#guard !check [need] [need]
#guard !check [⟨.iri rdfFirst,rdfType,.iri RDFS.rdfProperty⟩] [need]
#guard !check [⟨.bnode "s",owlSameAs,.iri rdfFirst⟩] [need]
#guard !check [ordinary] [⟨.iri rdfFirst,rdfType,.iri RDFS.rdfProperty⟩]

/-- Approved case. The theorem applies with either tuple option, under
either RDF reading and for all meanings given to the standard map. -/
theorem webOnt_I5_5_005 (only : ∀ u d, D.map u = some d → u ∈ VocabularyTables.datatypeNames)
    (multiple : Bool) : ¬ JointExpectations D multiple (premise classIRI) (conclusion classIRI) := by
  apply incompatible (standard only)
  · rintro ⟨t,mem,names⟩
    change t = _ at mem
    subst t
    exact (by decide +kernel : ¬ ((Statement.mk (.iri classIRI) rdfType (.iri owlClass)).s =
      .iri rdfFirst ∨ rdfType = rdfFirst ∨ (Object.iri owlClass) = .iri rdfFirst)) names
  · rintro _ ⟨t,mem,literal⟩
    change t = _ at mem
    subst t
    contradiction
  · exact ⟨⟨.bnode "list",rdfFirst,.iri classIRI⟩,.inr (.inr (.inr (.inl rfl))),rfl⟩

open Comprehension.PairTests

variable (only : ∀ u d, D.map u = some d → u ∈ VocabularyTables.datatypeNames)
  (multiple : Bool)

include only in
theorem webOnt_Class_006 : ¬ JointExpectations D multiple classPremise classGoal :=
  incompatible (standard only) classAbsent (fun t hit => (classNoTyped t hit).elim) classRequired

include only in
theorem webOnt_I5_24_002 : ¬ JointExpectations D multiple rangePremise rangeGoal :=
  incompatible (standard only) rangeAbsent (fun t hit => (rangeNoTyped t hit).elim) rangeRequired

open Comprehension.DeMorganTests (premise006 conclusion006 absent006 no_typed006 required006)

include only in
theorem webOnt_equivalentClass_006 : ¬ JointExpectations D multiple premise006 conclusion006 :=
  incompatible (standard only) absent006 (fun t hit => (no_typed006 t hit).elim) required006

include only in
theorem webOnt_equivalentClass_007 :
    ¬ JointExpectations D multiple Comprehension.DeMorganTests.premise Comprehension.DeMorganTests.conclusion :=
  incompatible (standard only) Comprehension.DeMorganTests.absent
    (fun t hit => (Comprehension.DeMorganTests.no_typed t hit).elim)
    Comprehension.DeMorganTests.required

#print axioms webOnt_I5_5_005
#print axioms webOnt_Class_006
#print axioms webOnt_I5_24_002
#print axioms webOnt_equivalentClass_006
#print axioms webOnt_equivalentClass_007
end L4Factoidal.OWL.RdfBased.FirstOmission.Tests
