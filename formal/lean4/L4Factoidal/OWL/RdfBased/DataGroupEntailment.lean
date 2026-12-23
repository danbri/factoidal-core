/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5, Tables 5.9,
5.10 and the informative Table 8.1.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §§1.4–1.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

The same literal occurs as object of three disjoint properties.
All three assertions use one RDF 2004 assignment. The list of
properties in the premise and the list of subjects in the conclusion
have separate blank-node scopes and separate existence conditions.
-/
import L4Factoidal.OWL.RdfBased.GroupEntailment

namespace L4Factoidal.OWL.RdfBased.DataGroupEntailment
open L4Factoidal.RDF Spec2004 RL Comprehension
open GroupGraph (Labels)
open GroupEntailment (ResourceIn Resources graph2004 differentConclusion)
open PropertyGroupWitness (Members members_iff)
open VocabularyTables (owlOntology)

variable {i : RDF.Interp} {v : Vocabulary} {l : Assignment i}
  {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {extra : Assumptions}
  {params : Parameters i} {embed : A → i.idom}

/-- Semantic consequence.
Says: disjoint properties sharing a value have distinct sources.
Does not say: those sources occur in any RDF list. -/
theorem distinct_sources (h : RelationTables i) {ps xs : List i.idom} {y : i.idom}
    (group : Members i owlAllDisjointProperties ps) (len : xs.length = ps.length)
    (edges : ∀ j : Fin xs.length, i.iext (ps.get (j.cast len)) (xs.get j) y) :
    xs.Nodup :=
  DataClash.sources ((members_iff h.allDisjointProperties).mp group).2 len edges

variable (m n : Labels) (p q r a b c : WfIri) (value : Object)

/-- Only the property list and its ontology header are resource-only. -/
def group : Graph2004 :=
  graph2004 (GroupGraph.graph m owlAllDisjointProperties p q r) (by
    simp [Resources,GroupGraph.graph,or_imp,forall_and,ResourceIn])

/-- The shared object retains its RDF 2004 syntactic form, including
the distinction between plain strings and typed strings. -/
def premise : Graph2004 :=
  (group m p q r).union fun t =>
    t = ⟨.iri p,rdfType,.iri owlDatatypeProperty⟩ ∨
    t = ⟨.iri q,rdfType,.iri owlDatatypeProperty⟩ ∨
    t = ⟨.iri r,rdfType,.iri owlDatatypeProperty⟩ ∨
    t = ⟨.iri a,p,value⟩ ∨ t = ⟨.iri b,q,value⟩ ∨ t = ⟨.iri c,r,value⟩

/-- Interpretation lemma.
Says: the premise supplies a header and distinct denotations for the subjects.
Does not say: distinct IRIs alone have distinct denotations. -/
theorem facts (sem : Rdf2004.Interpretation D multiple v l params embed)
    (sat : Spec2004.Satisfies v l (premise m p q r a b c value)) :
    (∃ o, icext i o (i.iIri owlOntology)) ∧ [i.iIri a,i.iIri b,i.iIri c].Nodup := by
  have g : Spec2004.Satisfies v l (group m p q r) := sat.mono (fun _ => Or.inl)
  unfold group at g
  obtain ⟨header,props⟩ := (GroupGraph.satisfies_iff m owlAllDisjointProperties p q r).mp
    ((GroupEntailment.satisfies_iff sem _).mp g).2
  obtain ⟨_,_,f,_,holds⟩ := satisfies_union.mp sat
  simp only [or_imp,forall_and,forall_eq] at holds
  obtain ⟨_,_,_,first,second,third⟩ := holds
  refine ⟨header,distinct_sources sem.tables.relations (y := l.object f value) props rfl ?_⟩
  rintro ⟨_ | _ | _ | k,hk⟩
  · exact first.2
  · exact second.2
  · exact third.2
  · change k + 3 < 3 at hk
    omega

/-- Vocabulary lemma.
Says: the interpretation covers all names in the conclusion.
Does not say: the conclusion is satisfied. -/
private theorem covered (sem : Rdf2004.Interpretation D multiple v l params embed)
    (cov : v.Covers (premise m p q r a b c value)) :
    v.Covers (differentConclusion n a b c) := by
  have ha : v.iri a := (cov ⟨.iri a,p,value⟩ (.inr (.inr (.inr (.inr (.inl rfl)))))).1
  have hb : v.iri b := (cov ⟨.iri b,q,value⟩ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).1
  have hc : v.iri c := (cov ⟨.iri c,r,value⟩ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))).1
  have known : ∀ t ∈ DifferentConclusion.graph n a b c,
      v.CoversSubject t.s ∧ v.iri t.p ∧ ResourceIn v.iri t.o := by
    simp [DifferentConclusion.graph,GroupGraph.graph,or_imp,forall_and,Vocabulary.CoversSubject,
      ResourceIn,ha,hb,hc,
      sem.names.1 owlOntology (by unfold Names.owl; decide +kernel),
      sem.names.1 owlAllDifferent (by unfold Names.owl; decide +kernel),
      sem.names.1 owlMembers (by unfold Names.owl; decide +kernel),sem.rdf.names rdfType (.inl (by decide)),
      sem.rdf.names rdfFirst (.inl (by decide)),sem.rdf.names rdfRest (.inl (by decide)),
      sem.rdf.names rdfNil (.inl (by decide))]
  rintro ⟨s,z,o⟩ ⟨ok,mem⟩
  obtain ⟨sub,pred,obj⟩ := known _ mem
  refine ⟨sub,pred,?_⟩
  cases o with
  | iri | bnode => exact obj
  | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
  | typed => contradiction

/-- Interpretation criterion.
Says: a reading of the subjects in the specified order suffices and is necessary.
Does not say: the premise's sequence of properties supplies this reading. -/
theorem witness_iff (sem : Rdf2004.Interpretation D multiple v l params embed)
    (sat : Spec2004.Satisfies v l (premise m p q r a b c value)) :
    Spec2004.Satisfies v l (differentConclusion n a b c) ↔
      ∃ t, SeqIs i t [i.iIri a,i.iIri b,i.iIri c] := by
  obtain ⟨header,distinct⟩ := facts m p q r a b c value sem sat
  have names := covered m n p q r a b c value sem sat.1
  unfold differentConclusion at names ⊢
  refine (GroupEntailment.satisfies_iff sem _).trans ((and_iff_right names).trans ?_)
  rw [DifferentConclusion.satisfies_iff,and_iff_right header,
    members_iff sem.tables.relations.allDifferent,and_iff_left distinct]

/-- Entailment criterion with explicit hypotheses.
Says: the sequence test applies in every model admitted by the caller.
Does not say: the additional hypotheses admit a model. -/
theorem entails_with_iff :
    EntailsWith extra D multiple (· = premise m p q r a b c value)
      (· = differentConclusion n a b c) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) params e,
        Rdf2004.Satisfies D multiple v l params e (premise m p q r a b c value) →
        Meets extra v l params → ∃ t, SeqIs i t [i.iIri a,i.iIri b,i.iIri c] := by
  constructor
  · rintro ent v i l params e ⟨sem,sat⟩ ext
    exact (witness_iff m n p q r a b c value sem sat).mp
      (ent v i l params e sem ext (by rintro _ rfl; exact sat) _ rfl)
  · rintro all v i l params e sem ext sat _ rfl
    exact (witness_iff m n p q r a b c value sem (sat _ rfl)).mpr
      (all v i l params e ⟨sem,sat _ rfl⟩ ext)

/-- Normative entailment criterion.
Says: every premise model must supply a sequence reading of the subjects.
Does not say: every OWL interpretation represents all sequences. -/
theorem entails_iff :
    Rdf2004.Entails D multiple (· = premise m p q r a b c value)
      (· = differentConclusion n a b c) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) params e,
        Rdf2004.Satisfies D multiple v l params e (premise m p q r a b c value) →
        ∃ t, SeqIs i t [i.iIri a,i.iIri b,i.iIri c] := by
  simpa [entails_without,Meets] using
    (entails_with_iff (D := D) (multiple := multiple)
      (extra := fun _ => False) m n p q r a b c value)

/-- Conditional consequence.
Says: the sequence condition from informative Table 8.1 suffices.
Does not say: that condition is part of Definition 4.2. -/
theorem with_sequences (seq : extra .sequences) :
    EntailsWith extra D multiple (· = premise m p q r a b c value)
      (· = differentConclusion n a b c) := by
  apply (entails_with_iff ..).mpr
  intro v i l params e sat ext
  exact (show Sequences i from ext _ seq) _

#print axioms distinct_sources
#print axioms facts
#print axioms covered
#print axioms witness_iff
#print axioms entails_with_iff
#print axioms entails_iff
#print axioms with_sequences
end L4Factoidal.OWL.RdfBased.DataGroupEntailment
