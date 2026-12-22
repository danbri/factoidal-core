/-
OWL 2 RDF-Based Semantics (2012), §§4.5 and 5.6, 5.8, 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §1.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

Premise and conclusion blank nodes have independent assignments.
An existential successor need have no name. A single assignment to
conclusion labels must realize all its required edges simultaneously.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.RDF.AssignmentAgreement

namespace L4Factoidal.OWL.RdfBased.ExistentialWitness
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {p : Parameters i} {α β : BnodeAssignment i.idom}
  {g : GraphDen}

/-- The subject and label refer to the conclusion. The filler class
is a term of the premise. A spelling shared across the graphs does
not identify the two denotations. -/
structure Witness where
  subject : Subject
  property : WfIri
  label : BNodeId
  filler : Term

def Witness.Holds (w : Witness) (i : RDF.Interp) (α β : BnodeAssignment i.idom) : Prop :=
  i.iext (i.iIri w.property) (denotSubject i β w.subject) (β w.label) ∧
    icext i (β w.label) (denotTerm i α w.filler)

/-- Such an assignment can copy premise triples whenever none of their
labels have been chosen as existential witnesses. -/
structure Realizes (i : RDF.Interp) (α β : BnodeAssignment i.idom) (W : Witness → Prop) : Prop where
  unchanged : ∀ b, (∀ w, W w → w.label ≠ b) → β b = α b
  holds : ∀ w, W w → w.Holds i α β

variable {W : Witness → Prop} {w : Witness}

theorem Realizes.empty (i : RDF.Interp) (α : BnodeAssignment i.idom) :
    Realizes i α α (fun _ => False) :=
  ⟨fun _ _ => rfl,fun _ h => h.elim⟩

theorem Realizes.copy (h : Realizes i α β W) {t : Triple}
    (unused : ∀ b ∈ tripleBnodes t, ∀ u, W u → u.label ≠ b)
    (fact : TripleHolds i α t) : TripleHolds i β t :=
  (tripleHolds_agree i (fun b hb => h.unchanged b (unused b hb))).mpr fact

/-- A new label must leave the subjects and objects of all witness
edges intact. Distinct labels need not denote distinct resources. -/
theorem Realizes.extend (h : Realizes i α β W)
    (different : w.label ∉ subjectBnodes w.subject)
    (fresh : ∀ u, W u → u.label ≠ w.label ∧ w.label ∉ subjectBnodes u.subject)
    (successor : ∃ y, i.iext (i.iIri w.property) (denotSubject i β w.subject) y ∧
      icext i y (denotTerm i α w.filler)) :
    ∃ γ, Realizes i α γ (fun u => u = w ∨ W u) := by
  obtain ⟨y,edge,mem⟩ := successor
  let γ : BnodeAssignment i.idom := fun b => if b = w.label then y else β b
  have keep (s : Subject) (absent : w.label ∉ subjectBnodes s) :
      denotSubject i γ s = denotSubject i β s := by
    apply denot_subject_agree i
    intro b hb
    exact if_neg (fun eq : b = w.label => absent (eq ▸ hb))
  refine ⟨γ,?_,?_⟩
  · intro b no
    exact (if_neg (Ne.symm (no w (.inl rfl)))).trans
      (h.unchanged b (fun u hu => no u (.inr hu)))
  · rintro u (rfl | seen)
    · have eq : γ u.label = y := if_pos rfl
      rw [Witness.Holds,eq,keep _ different]
      exact ⟨edge,mem⟩
    · obtain ⟨ne,absent⟩ := fresh u seen
      have eq : γ u.label = β u.label := if_neg ne
      rw [Witness.Holds,eq,keep _ absent]
      exact h.holds u seen

/-- Sufficient graph evidence of extension inclusion. Class
equivalence is bidirectional. Subclass assertions are directional. -/
def Below (g : GraphDen) (c : Term) (r : Subject) : Prop :=
  c = r.toTerm ∨ (⟨r,owlEquivalentClass,c⟩ : Triple) ∈ g ∨
    ∃ u, c = u.toTerm ∧
      ((⟨u,rdfsSubClassOf,r.toTerm⟩ : Triple) ∈ g ∨ (⟨u,owlEquivalentClass,r.toTerm⟩ : Triple) ∈ g)

private theorem subject (s : Subject) : denotTerm i α s.toTerm = denotSubject i α s := by
  cases s <;> rfl

theorem Below.member (h : SemanticTables i p) (holds : GraphDen.HoldsAll i α g)
    {c : Term} {r : Subject} (below : Below g c r) {x : i.idom}
    (mem : icext i x (denotTerm i α c)) : icext i x (denotSubject i α r) := by
  rcases below with rfl | rev | ⟨u,rfl,sub|eq⟩
  · rwa [subject] at mem
  · exact (((h.relations.equivalentClass _ _).mp (holds _ rev)).2.2 x).mpr mem
  · rw [subject] at mem
    rw [← subject (α := α) r]
    exact ((h.relations.subClassOf _ _).mp (holds _ sub)).2.2 x mem
  · rw [subject] at mem
    rw [← subject (α := α) r]
    exact (((h.relations.equivalentClass _ _).mp (holds _ eq)).2.2 x).mp mem

/-- Table 5.6 gives existence even if no existing name for the
successor is known. The source itself can be an earlier witness. -/
theorem successor (h : SemanticTables i p) (holds : GraphDen.HoldsAll i α g)
    {r : Subject} {c filler : Term} {q : WfIri} {x : i.idom}
    (mem : icext i x (denotTerm i α c)) (below : Below g c r)
    (onProperty : (⟨r,owlOnProperty,.iri q⟩ : Triple) ∈ g)
    (someValues : (⟨r,owlSomeValuesFrom,filler⟩ : Triple) ∈ g) :
    ∃ y, i.iext (i.iIri q) x y ∧ icext i y (denotTerm i α filler) :=
  (h.restrictions.someValues _ _ _ (holds _ someValues) (holds _ onProperty) x).mp
    (below.member h holds mem)

#print axioms Realizes.copy
#print axioms Realizes.extend
#print axioms Below.member
#print axioms successor
end L4Factoidal.OWL.RdfBased.ExistentialWitness
