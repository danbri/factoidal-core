/-
New-Feature-Keys-007, Approved negative entailment. The structural
inputs below are the non-conclusions in the two normative forms.
This proof begins at those axiom sets. The catalogue harness checks
the actual reader outputs separately.
-/
import L4Factoidal.OWL.TypingCheck
import L4Factoidal.OWL.DirectProjection

namespace L4Factoidal.OWL.TypingCheck.Keys007
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

def man : WfIri := ⟨"http://example.org/Man",rfl⟩
def peter : WfIri := ⟨"http://example.org/Peter",rfl⟩
def assertion := Axiom.classAssertion [] (.cls man) (.named peter)
def decl := Axiom.declaration [] .cls man
def functional : Ontology := { axioms := [assertion] }
def rdf : Ontology := { axioms := [decl,assertion] }

theorem logical : DS.logicalIds functional.written.axioms = DS.logicalIds rdf.written.axioms := by
  unfold DS.logicalIds
  congr 1
  funext a
  apply propext
  simp [DS.logicalAxioms, functional, rdf, Ontology.written, or_and_right, exists_or,
    decl, DS.logicalPart]

theorem same_question {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (P : DS.Ontology) :
    DS.Entails v P functional.written.axioms ↔ DS.Entails v P rdf.written.axioms :=
  DS.entails_of_logicalIds v rfl logical

private def names : List Entry := [(.cls,man),(.namedIndividual,peter)]

private theorem only {k : EntityKind} {i : WfIri}
    (occ : Entity.inAxiom (axiomId assertion) k i) : (k,i) ∈ names := by
  have cls : Entity.inClass k i (classId (.cls man)) → (k,i) ∈ names := by
    intro use
    cases use with
    | here e => exact List.mem_cons.mpr (.inl (Prod.ext e.1 e.2))
    | child edge _ => obtain ⟨_,h,_⟩ := edge; exact False.elim h
  have obj (p : ObjPropExpr) (use : ClassUses p (classId (.cls man))) : False := by
    cases use with
    | here e => exact e
    | child edge _ => obtain ⟨_,h,_⟩ := edge; exact h
  cases k with
  | objectProperty => exact False.elim (occ.elim (obj _) (obj _))
  | datatype =>
    rcases occ with h | ⟨_,⟨_,e,_⟩,_⟩
    · change Datatype.inClass (classId (.cls man)) i at h
      cases h with
      | here e => exact False.elim e
      | child edge _ => obtain ⟨_,bad,_⟩ := edge; exact False.elim bad
    · cases e
  | annotationProperty =>
    rcases occ with h | ⟨_,⟨_,e,_⟩,_⟩
    · exact False.elim h
    · cases e
  | cls | dataProperty | namedIndividual =>
    rcases occ with h | ⟨e,f⟩
    · exact cls h
    · simp [names,e,Individual.named.inj f]

private theorem fs_names : Enumerates names (ontologyId functional.written).axioms := by
  intro k i
  constructor
  · intro h
    refine ⟨_,⟨assertion,by simp [functional,Ontology.written],rfl⟩,?_⟩
    simp [names] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl (.here ⟨rfl,rfl⟩)
    · exact .inr ⟨rfl,rfl⟩
  · rintro ⟨_,⟨a,h,rfl⟩,use⟩
    simp [functional,Ontology.written] at h
    subst a
    exact only use

private theorem rdf_names : Enumerates names (ontologyId rdf.written).axioms := by
  intro k i
  constructor
  · intro h
    obtain ⟨_,⟨a,mem,rfl⟩,use⟩ := (fs_names k i).mp h
    exact ⟨_,⟨a,List.mem_cons_of_mem _ mem,rfl⟩,use⟩
  · rintro ⟨_,⟨a,h,rfl⟩,use⟩
    simp [rdf,Ontology.written] at h
    rcases h with rfl | rfl
    · cases k <;> simp [decl,axiomId,Entity.inAxiom,Entity.inBody,Entity.annotationUse,
        Entity.annotationBody,Uses,Datatype.inAxiom,Datatype.inBody,Datatype.annotations,
        images,image,members,names] at use ⊢
      exact use
    · exact only use

/-- Peter needs no declaration for §5.8.1. Both readings fail the
separate §5.8.2 test for the named individual. The missing declaration
of Man prevents only the Functional reading from satisfying §5.8.1. -/
theorem different_typing :
    check functional = ⟨false,true,false⟩ ∧ check rdf = ⟨true,true,false⟩ := by
  rw [(check_spec functional).unique (review_spec functional fs_names),
      (check_spec rdf).unique (review_spec rdf rdf_names)]
  decide +kernel

theorem distinction : ¬ Typing (ontologyId functional.written).axioms ∧
    Typing (ontologyId rdf.written).axioms := by
  rw [← check_iff, ← check_iff, different_typing.1, different_typing.2]
  exact ⟨by decide, rfl⟩

#print axioms logical
#print axioms same_question
#print axioms different_typing
#print axioms distinction
end L4Factoidal.OWL.TypingCheck.Keys007
