/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5, Tables 5.4,
5.10 and the informative Tables 8.1 and 8.2.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §§0.3 and 1.4–1.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

Both complete premise/conclusion pairs use only IRIs and blank nodes.
The same interpretation and vocabulary must work for both graphs,
but their blank-node assignments are independent. The equivalences
characterise entailment without assuming that the premises have models.
The implications using §8 are separate hypotheses, not part of §4.
-/
import L4Factoidal.OWL.RdfBased.DifferentConclusion
import L4Factoidal.OWL.RdfBased.DisjointConclusion
import L4Factoidal.OWL.RdfBased.ComprehensionScope

namespace L4Factoidal.OWL.RdfBased.GroupEntailment
open L4Factoidal.RDF Spec2004 RL Comprehension
open GroupGraph (Labels)
open VocabularyTables (owlOntology)

/-! ## The common part of the two graph languages -/

def ResourceIn (names : WfIri → Prop) : Term → Prop
  | .iri u => names u
  | .bnode _ => True
  | _ => False

def Resources (g : GraphDen) : Prop := ∀ t ∈ g, ResourceIn (fun _ => True) t.o

/-- Inverse image under statement projection. Requiring every object
to be a resource excludes both loss of triples and literal ambiguity. -/
def graph2004 (g : GraphDen) (_ : Resources g) : Graph2004 :=
  fun t => ∃ ok : t.o.Projectable, t.project ok ∈ g

variable {g : GraphDen} {i : RDF.Interp} {v : Vocabulary} {l : Assignment i}
  {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {extra : Assumptions}
  {params : Parameters i} {embed : A → i.idom}

theorem projectable (r : Resources g) : (graph2004 g r).Projectable :=
  fun _ mem => mem.choose

theorem project (r : Resources g) :
    (graph2004 g r).project (projectable r) = g := by
  apply GraphDen.ext
  intro t
  rw [Graph2004.mem_project_iff]
  constructor
  · rintro ⟨_,mem,rfl⟩
    exact mem.choose_spec
  · intro mem
    have ok := r t mem
    obtain ⟨s,p,o⟩ := t
    cases o with
    | iri u => exact ⟨⟨s,p,.iri u⟩,⟨True.intro,mem⟩,rfl⟩
    | bnode b => exact ⟨⟨s,p,.bnode b⟩,⟨True.intro,mem⟩,rfl⟩
    | literal | tripleTerm => contradiction

theorem satisfies_iff (sem : Rdf2004.Interpretation D multiple v l params embed)
    (r : Resources g) :
    Spec2004.Satisfies v l (graph2004 g r) ↔
      v.Covers (graph2004 g r) ∧ GraphDen.Satisfies i g := by
  have agree : Compatible l (graph2004 g r) (projectable r) := by
    rintro a ⟨s,p,o⟩ mem
    have ok := r _ mem.choose_spec
    cases o with
    | iri | bnode => rfl
    | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
    | typed => contradiction
  obtain ⟨_,_,rdf⟩ := sem.rdf.rdfs D.xml
  rw [rdf.satisfies_project agree,project]

private theorem covers {r : Resources g}
    (known : ∀ t ∈ g, v.CoversSubject t.s ∧ v.iri t.p ∧ ResourceIn v.iri t.o) :
    v.Covers (graph2004 g r) := by
  rintro ⟨s,p,o⟩ ⟨ok,mem⟩
  obtain ⟨sub,pred,obj⟩ := known _ mem
  refine ⟨sub,pred,?_⟩
  cases o with
  | iri | bnode => exact obj
  | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
  | typed => contradiction

/-- Reduce a pair of singleton collections to a condition in every
model of the premise. The condition can depend on the interpretation. -/
private theorem entailsWith_iff {src dst : Graph2004} {P : RDF.Interp → Prop}
    (reduce : ∀ v (i : RDF.Interp) (l : Assignment i) p e,
      Rdf2004.Satisfies D multiple v l p e src → (Spec2004.Satisfies v l dst ↔ P i)) :
    EntailsWith extra D multiple (· = src) (· = dst) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) p e,
        Rdf2004.Satisfies D multiple v l p e src → Meets extra v l p → P i := by
  constructor
  · intro ent v i l p e sat ext
    exact (reduce v i l p e sat).mp
      (ent v i l p e sat.1 ext (by rintro _ rfl; exact sat.2) _ rfl)
  · rintro all v i l p e sem ext sat _ rfl
    exact (reduce v i l p e ⟨sem,sat _ rfl⟩).mpr (all v i l p e ⟨sem,sat _ rfl⟩ ext)

/-! ## New-Feature-DisjointObjectProperties-002 -/

section Different
variable (m n : Labels) (p q r x a b c : WfIri)

def differentPremise : Graph2004 :=
  graph2004 (DifferentConclusion.premise m p q r x a b c) (by
    simp [Resources,DifferentConclusion.premise,GroupGraph.graph,or_imp,forall_and,ResourceIn])

def differentConclusion : Graph2004 :=
  graph2004 (DifferentConclusion.graph n a b c) (by
    simp [Resources,DifferentConclusion.graph,GroupGraph.graph,or_imp,forall_and,ResourceIn])

private theorem different_covered (sem : Rdf2004.Interpretation D multiple v l params embed)
    (cov : v.Covers (differentPremise m p q r x a b c)) :
    v.Covers (differentConclusion n a b c) := by
  have ha : v.iri a := (cov ⟨.iri x,p,.iri a⟩ ⟨True.intro,.inr (.inl (.inl (.inr rfl)))⟩).2.2
  have hb : v.iri b := (cov ⟨.iri x,q,.iri b⟩ ⟨True.intro,.inr (.inl (.inr rfl))⟩).2.2
  have hc : v.iri c := (cov ⟨.iri x,r,.iri c⟩ ⟨True.intro,.inr (.inr rfl)⟩).2.2
  apply covers
  simp [DifferentConclusion.graph,GroupGraph.graph,or_imp,forall_and,Vocabulary.CoversSubject,
    ResourceIn,ha,hb,hc,
    sem.names.1 owlOntology (by unfold Names.owl; decide +kernel),
    sem.names.1 owlAllDifferent (by unfold Names.owl; decide +kernel),
    sem.names.1 owlMembers (by unfold Names.owl; decide +kernel),sem.rdf.names rdfType (.inl (by decide)),
    sem.rdf.names rdfFirst (.inl (by decide)),sem.rdf.names rdfRest (.inl (by decide)),
    sem.rdf.names rdfNil (.inl (by decide))]

theorem different_with_iff :
    EntailsWith extra D multiple (· = differentPremise m p q r x a b c)
      (· = differentConclusion n a b c) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) params e,
        Rdf2004.Satisfies D multiple v l params e (differentPremise m p q r x a b c) →
        Meets extra v l params → ∃ t, SeqIs i t [i.iIri a,i.iIri b,i.iIri c] := by
  apply entailsWith_iff
  rintro v i l params e ⟨sem,sat⟩
  have names := different_covered m n p q r x a b c sem sat.1
  unfold differentPremise at sat
  unfold differentConclusion at names ⊢
  refine (satisfies_iff sem _).trans ((and_iff_right names).trans ?_)
  exact DifferentConclusion.from_premise n a b c sem.tables.relations
    ((satisfies_iff sem _).mp sat).2

/-- In the normative semantics a reading of the three targets, in
order, must exist in every premise model. Table 5.10 supplies the
AllDifferent witness once that reading exists. -/
theorem different_iff :
    Rdf2004.Entails D multiple (· = differentPremise m p q r x a b c)
      (· = differentConclusion n a b c) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) params e,
        Rdf2004.Satisfies D multiple v l params e (differentPremise m p q r x a b c) →
        ∃ t, SeqIs i t [i.iIri a,i.iIri b,i.iIri c] := by
  simpa [entails_without,Meets] using
    (different_with_iff (D := D) (multiple := multiple) (extra := fun _ => False) m n p q r x a b c)

/-- Informative Table 8.1 supplies the ordered reading. -/
theorem with_sequences (seq : extra .sequences) :
    EntailsWith extra D multiple (· = differentPremise m p q r x a b c)
      (· = differentConclusion n a b c) := by
  apply (different_with_iff ..).mpr
  intro v i l params e sat ext
  exact (show Sequences i from ext _ seq) _

end Different

/-! ## DisjointClasses-003 -/

section Disjoint
variable (n : Labels) (x a b c : WfIri) {o left right : BNodeId}

def disjointPremise : Graph2004 :=
  graph2004 (DisjointConclusion.premise n x a b c) (by
    simp [Resources,DisjointConclusion.premise,GroupGraph.graph,or_imp,forall_and,ResourceIn])

def disjointConclusion (o left right : BNodeId) : Graph2004 :=
  graph2004 (DisjointConclusion.graph x b c o left right) (by
    change ∀ t, (DisjointConclusion.graph x b c o left right).holds t → _
    simp [DisjointConclusion.graph,or_imp,forall_and,ResourceIn])

private theorem disjoint_covered (sem : Rdf2004.Interpretation D multiple v l params embed)
    (cov : v.Covers (disjointPremise n x a b c)) :
    v.Covers (disjointConclusion x b c o left right) := by
  have hx : v.iri x := (cov ⟨.iri x,rdfType,.iri a⟩ ⟨True.intro,.inr (.inr rfl)⟩).1
  have hb : v.iri b :=
    (cov ⟨.iri b,rdfType,.iri owlClass⟩ ⟨True.intro,.inr (.inl (.inl (.inr rfl)))⟩).1
  have hc : v.iri c :=
    (cov ⟨.iri c,rdfType,.iri owlClass⟩ ⟨True.intro,.inr (.inl (.inr rfl))⟩).1
  apply covers
  change ∀ t, (DisjointConclusion.graph x b c o left right).holds t → _
  simp [DisjointConclusion.graph,or_imp,forall_and,Vocabulary.CoversSubject,ResourceIn,hx,hb,hc,
    sem.names.1 owlOntology (by unfold Names.owl; decide +kernel),
    sem.names.1 owlClass (by unfold Names.owl; decide +kernel),
    sem.names.1 owlComplementOf (by unfold Names.owl; decide +kernel),sem.rdf.names rdfType (.inl (by decide))]

variable (ol : o ≠ left) (orr : o ≠ right) (lr : left ≠ right)
include ol orr lr

theorem disjoint_with_iff :
    EntailsWith extra D multiple (· = disjointPremise n x a b c)
      (· = disjointConclusion x b c o left right) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) params e,
        Rdf2004.Satisfies D multiple v l params e (disjointPremise n x a b c) →
        Meets extra v l params →
          (∃ z, i.iext (i.iIri owlComplementOf) z (i.iIri b)) ∧
          (∃ z, i.iext (i.iIri owlComplementOf) z (i.iIri c)) := by
  apply entailsWith_iff
  rintro v i l params e ⟨sem,sat⟩
  have names := disjoint_covered (o := o) (left := left) (right := right) n x a b c sem sat.1
  unfold disjointPremise at sat
  unfold disjointConclusion at names ⊢
  refine (satisfies_iff sem _).trans ((and_iff_right names).trans ?_)
  exact DisjointConclusion.from_premise sem.tables ol orr lr ((satisfies_iff sem _).mp sat).2

/-- For separate blank labels the normative obligation is precisely
the existence of two complementary classes. Their resources may coincide. -/
theorem disjoint_iff :
    Rdf2004.Entails D multiple (· = disjointPremise n x a b c)
      (· = disjointConclusion x b c o left right) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) params e,
        Rdf2004.Satisfies D multiple v l params e (disjointPremise n x a b c) →
          (∃ z, i.iext (i.iIri owlComplementOf) z (i.iIri b)) ∧
          (∃ z, i.iext (i.iIri owlComplementOf) z (i.iIri c)) := by
  simpa [entails_without,Meets] using
    (disjoint_with_iff (D := D) (multiple := multiple) (extra := fun _ => False) n x a b c ol orr lr)

/-- The complement row of informative Table 8.2 applies to the two
classes declared in the premise. No sequence comprehension is used. -/
theorem with_booleans (bool : extra .booleans) :
    EntailsWith extra D multiple (· = disjointPremise n x a b c)
      (· = disjointConclusion x b c o left right) := by
  apply (disjoint_with_iff n x a b c ol orr lr).mpr
  rintro v i l params e ⟨sem,_,_,holds⟩ ext
  have booleans : Booleans i := ext _ bool
  have hb := holds ⟨.iri b,rdfType,.iri owlClass⟩ ⟨True.intro,.inr (.inl (.inl (.inr rfl)))⟩
  have hc := holds ⟨.iri c,rdfType,.iri owlClass⟩ ⟨True.intro,.inr (.inl (.inr rfl))⟩
  exact ⟨booleans.complementOf _ ((sem.tables.vocabulary.classes.cls.2 _).mp hb.2),
    booleans.complementOf _ ((sem.tables.vocabulary.classes.cls.2 _).mp hc.2)⟩

end Disjoint

#print axioms project
#print axioms satisfies_iff
#print axioms different_with_iff
#print axioms different_iff
#print axioms with_sequences
#print axioms disjoint_with_iff
#print axioms disjoint_iff
#print axioms with_booleans
end L4Factoidal.OWL.RdfBased.GroupEntailment
