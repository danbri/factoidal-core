/-
WebOnt-imports-011, Approved OWL 2 Test Suite. Hand transcription
of the three RDF/XML documents in third_party/testing/owl/all.rdf.
The statements are given directly in RDF 2004 abstract syntax.

RDF-Based Semantics §§4.2–4.5. The two-graph premise has one model.
If the imported document is omitted, a different model refutes the
conclusion while satisfying the owl:imports triple in the root.
-/
import L4Factoidal.OWL.RdfBased.ImportFragmentModel

namespace L4Factoidal.OWL.RdfBased.ImportExample
open L4Factoidal.RDF Spec2004 RL Model.Expanded
open VocabularyTables (owlOntology owlImports)

def main : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/premises011",rfl⟩
def aux : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support011-A",rfl⟩
def socrates : WfIri := ⟨"http://example.org/data#Socrates",rfl⟩
def man : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support011-A#Man",rfl⟩
def mortal : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support011-A#Mortal",rfl⟩

def root : Graph2004 := fun t =>
  t = ⟨.iri main,rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri main,owlImports,.iri aux⟩ ∨
  t = ⟨.iri socrates,rdfType,.iri man⟩

def support : Graph2004 := fun t =>
  t = ⟨.iri aux,rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri man,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri man,rdfsSubClassOf,.iri mortal⟩ ∨
  t = ⟨.iri mortal,rdfType,.iri owlClass⟩

def goal : Graph2004 := fun t =>
  t = ⟨.bnode "b0",rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri socrates,rdfType,.iri mortal⟩ ∨
  t = ⟨.iri mortal,rdfType,.iri owlClass⟩

variable {o : JointDatatypes.Options} (pair : XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
local notation "Joint" => JointDatatypes.rdf o AliasJoint.admitted tag r

include pair in
/-- Interpret both classes as the universal class in a single model. -/
theorem consistent :
    Rdf2004.Consistent Joint multiple (fun g => g = root ∨ g = support) := by
  apply ImportFragment.consistent (bottom := fun _ => false) pair tag r multiple
  rintro _ (rfl | rfl)
  · rintro _ (rfl | rfl | rfl) <;> decide +kernel
  · rintro _ (rfl | rfl | rfl | rfl) <;> decide +kernel

private def emptyAt (x : WfIri) := decide (x = mortal)

include pair in
/-- Mortal is in the vocabulary, so refutation does not rely on
omitting the name. Its empty extension falsifies a ground statement
regardless of the assignment to the anonymous ontology header. -/
theorem root_countermodel :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p e,
      Rdf2004.Satisfies Joint multiple v l p e root ∧ v.Covers goal ∧
        ¬ Spec2004.Satisfies v l goal := by
  have ok : ImportFragment.Accepts emptyAt (· = root) := by
    rintro _ rfl _ (rfl | rfl | rfl) <;> decide +kernel
  have miss : ImportFragment.rejects emptyAt socrates mortal = true := by decide +kernel
  obtain ⟨v,i,l,p,e,sem,sat,covered,no⟩ :=
    ImportFragment.countermodel pair tag r multiple ok miss
  have hr := sat root rfl
  refine ⟨v,i,l,p,e,⟨sem,hr⟩,?_,?_⟩
  · have header := hr.1 _ (.inl rfl)
    have person := covered _ rfl
    rintro _ (rfl | rfl | rfl)
    · exact ⟨trivial,header.2⟩
    · exact person
    · exact ⟨person.2.2,person.2.1,sem.names.1 owlClass (by unfold Names.owl; decide +kernel)⟩
  · exact fun holds => no (holds.mono (by rintro _ rfl; exact .inr (.inl rfl)))

include pair in
/-- The import link alone does not force Socrates into Mortal. -/
theorem root_nonentailment :
    ¬ Rdf2004.Entails Joint multiple (· = root) (· = goal) := by
  obtain ⟨v,i,l,p,e,⟨sem,sat⟩,_,miss⟩ := root_countermodel pair tag r multiple
  exact fun ent => miss (ent v i l p e sem (by rintro _ rfl; exact sat) _ rfl)

#print axioms consistent
#print axioms root_countermodel
#print axioms root_nonentailment
end L4Factoidal.OWL.RdfBased.ImportExample
