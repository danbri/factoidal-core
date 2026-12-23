/-
OWL 2 RDF-Based Semantics (2012), §§4.2–4.5 and Tables 5.2 and 5.11.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §§1.4–1.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

An ordered property path in a graph can witness a ground consequence.
An anonymous ontology header also requires a member of IX. Its label
is scoped to the conclusion. A separate declaration of the superproperty
follows from the meaning of the chain even when no declaration occurs
in the premise.
-/
import L4Factoidal.OWL.RdfBased.OntologyHeader

namespace L4Factoidal.OWL.RdfBased.ChainConclusion
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)

/-- A resource in object position can also occur as a subject. -/
def resource : Subject → Object
  | .iri u => .iri u
  | .bnode b => .bnode b

/-- One nonempty sequence from a list head, with a matching path from
the second argument to the named endpoint. Other first or rest values
and repeated properties or cells are allowed. -/
inductive Walk (g : Graph2004) : Subject → Subject → WfIri → Prop
  | single {s x : Subject} {q z : WfIri}
      (first : g ⟨s,rdfFirst,.iri q⟩) (last : g ⟨s,rdfRest,.iri rdfNil⟩)
      (edge : g ⟨x,q,.iri z⟩) : Walk g s x z
  | step {s t x y : Subject} {q z : WfIri}
      (first : g ⟨s,rdfFirst,.iri q⟩) (next : g ⟨s,rdfRest,resource t⟩)
      (edge : g ⟨x,q,resource y⟩) (rest : Walk g t y z) : Walk g s x z

/-- An anonymous ontology declaration and a ground edge. -/
def goal (b : BNodeId) (p x z : WfIri) : Graph2004 :=
  (OntologyHeader.anonymous b).union (Graph2004.singleton ⟨.iri x,p,.iri z⟩)

/-- The same graph with an explicit object property declaration. -/
def declared (b : BNodeId) (p x z : WfIri) : Graph2004 :=
  (OntologyHeader.anonymous b).union (fun u =>
    u = ⟨.iri x,p,.iri z⟩ ∨ u = ⟨.iri p,rdfType,.iri owlObjectProperty⟩)

variable {g : Graph2004} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
    {a : BnodeAssignment i.idom} {s : Subject} {p x z : WfIri}

/-- Coverage.
Says: both ends of a nonempty syntactic path occur in the input.
Does not say: every interpretation-level path uses named resources. -/
theorem Walk.covered {u : Subject} (path : Walk g s u z) (cov : v.Covers g) :
    v.CoversSubject u ∧ v.iri z := by
  induction path with
  | single _ _ edge => exact ⟨(cov _ edge).1,(cov _ edge).2.2⟩
  | step _ _ edge _ ih => exact ⟨(cov _ edge).1,ih.2⟩

/-- Denotation.
Says: every resource has the same value in subject and object positions
under the same assignment.
Does not say: two graphs share a blank node assignment. -/
private theorem value (l : Assignment i) (a : BnodeAssignment i.idom) (t : Subject) :
    l.object a (resource t) = denotSubject i a t := by
  cases t <;> rfl

/-- Interpretation.
Says: one assignment to the graph witnesses both the ordered property
sequence and the path along that very sequence.
Does not say: the list has a unique reading. -/
theorem Walk.interpret {u : Subject} (path : Walk g s u z)
    (holds : ∀ t, g t → Spec2004.Holds l a t) :
    ∃ qs, SeqIs i (denotSubject i a s) qs ∧
      PropertyPath i qs (denotSubject i a u) (i.iIri z) := by
  induction path with
  | @single s u q z first last edge =>
    exact ⟨[i.iIri q],⟨_,(holds _ first).2,(holds _ last).2,rfl⟩,⟨_,(holds _ edge).2,rfl⟩⟩
  | @step s t u y q z first next edge _ ih =>
    obtain ⟨qs,seq,steps⟩ := ih
    have tail := (holds _ next).2
    have link := (holds _ edge).2
    simp only [value] at tail link
    exact ⟨i.iIri q :: qs,⟨_,(holds _ first).2,tail,seq⟩,⟨_,link,steps⟩⟩

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {params : Parameters i} {embed : A → i.idom}

/-- Semantic equivalence.
Says: the explicit object property declaration for any predicate
already used in a graph leaves RDF-Based truth unchanged.
Does not say: adding it preserves the structural mapping of the graph. -/
theorem predicate_iff (sem : Rdf2004.Interpretation D multiple v l params embed)
    {u : Subject} {w : Object} (edge : g ⟨u,p,w⟩) :
    Spec2004.Satisfies v l g ↔ Spec2004.Satisfies v l
      (g.union (Graph2004.singleton ⟨.iri p,rdfType,.iri owlObjectProperty⟩)) := by
  refine ⟨?_,fun sat => sat.mono (fun _ h => .inl h)⟩
  rintro ⟨cov,a,holds⟩
  have object := (sem.tables.vocabulary.classes.objectProperty.2 _).mpr (holds _ edge).1
  have ty := sem.rdf.names rdfType (.inl (by decide))
  have cls := sem.names.1 owlObjectProperty (by unfold Names.owl; decide +kernel)
  refine ⟨?_,a,?_⟩
  · rintro t (h | rfl)
    · exact cov t h
    · exact ⟨(cov _ edge).2.1,ty,cls⟩
  · rintro t (h | rfl)
    · exact holds t h
    · exact ⟨sem.rdf.properties _ _ _ object,object⟩

/-- Semantic equivalence.
Says: the two targets have the same truth value in every RDF-Based
interpretation, independently of the premise.
Does not say: their sets of RDF statements are equal. -/
theorem goal_iff_declared (sem : Rdf2004.Interpretation D multiple v l params embed)
    (b : BNodeId) (p x z : WfIri) :
    Spec2004.Satisfies v l (goal b p x z) ↔ Spec2004.Satisfies v l (declared b p x z) := by
  have eq : declared b p x z = (goal b p x z).union
      (Graph2004.singleton ⟨.iri p,rdfType,.iri owlObjectProperty⟩) :=
    Graph2004.ext fun _ => or_assoc.symm
  rw [eq]
  exact predicate_iff sem (u := .iri x) (w := .iri z) (.inr rfl)

/-- Interpretation criterion.
Says: in a model with the chain and a matching path, the strengthened
goal is true exactly when the ontology class is inhabited.
Does not say: the premise must contain an explicit declaration of p. -/
theorem declared_iff (sem : Rdf2004.Interpretation D multiple v l params embed)
    (sat : Spec2004.Satisfies v l g) (ax : g ⟨.iri p,owlPropertyChainAxiom,resource s⟩)
    (path : Walk g s (.iri x) z) (b : BNodeId) :
    Spec2004.Satisfies v l (declared b p x z) ↔ OntologyHeader.HasOntology i := by
  rw [← goal_iff_declared sem]
  unfold goal
  rw [OntologyHeader.adjoin_iff sem (by
    rintro ⟨t,mem,use⟩
    cases mem
    simp [Statement.Uses] at use)]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨cov,a,holds⟩ := sat
  obtain ⟨cx,cz⟩ := path.covered cov
  obtain ⟨qs,seq,edges⟩ := path.interpret holds
  have relation := (holds _ ax).2
  simp only [value] at relation
  obtain ⟨ip,_,close⟩ := (sem.tables.properties.chain _ _ _ seq).mp relation
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨cx,(cov _ ax).1,cz⟩,a,?_⟩
  rintro t rfl
  exact ⟨ip,close _ _ edges⟩

/-- Entailment.
Says: a premise ontology header supplies the additional witness for
either goal, for every choice of the conclusion's blank label.
Does not say: a given premise has a model. -/
theorem entails (D : Rdf2004.Specification A) (multiple : Bool) (b : BNodeId)
    {h : Subject} (header : g ⟨h,rdfType,.iri owlOntology⟩)
    (ax : g ⟨.iri p,owlPropertyChainAxiom,resource s⟩)
    (path : Walk g s (.iri x) z) :
    Rdf2004.Entails D multiple (· = g) (· = goal b p x z) ∧
    Rdf2004.Entails D multiple (· = g) (· = declared b p x z) := by
  have strong : Rdf2004.Entails D multiple (· = g) (· = declared b p x z) := by
    rintro v i l params embed sem sat _ rfl
    apply (declared_iff sem (sat _ rfl) ax path b).mpr
    obtain ⟨_,a,holds⟩ := sat _ rfl
    exact ⟨denotSubject i a h,(holds _ header).2⟩
  refine ⟨?_,strong⟩
  rintro v i l params embed sem sat _ rfl
  exact (goal_iff_declared sem _ _ _ _).mpr (strong _ _ _ _ _ sem sat _ rfl)

/-- Specialisation.
Says: two RDF list positions and the corresponding two edges suffice
even when the superproperty occurs inside its own chain.
Does not say: an arbitrary such superproperty is transitive. -/
theorem two (D : Rdf2004.Specification A) (multiple : Bool) (b : BNodeId)
    {h s t : BNodeId} {q r y : WfIri}
    (header : g ⟨.bnode h,rdfType,.iri owlOntology⟩)
    (ax : g ⟨.iri p,owlPropertyChainAxiom,.bnode s⟩)
    (first : g ⟨.bnode s,rdfFirst,.iri q⟩) (next : g ⟨.bnode s,rdfRest,.bnode t⟩)
    (second : g ⟨.bnode t,rdfFirst,.iri r⟩) (last : g ⟨.bnode t,rdfRest,.iri rdfNil⟩)
    (left : g ⟨.iri x,q,.iri y⟩) (right : g ⟨.iri y,r,.iri z⟩) :
    Rdf2004.Entails D multiple (· = g) (· = goal b p x z) ∧
    Rdf2004.Entails D multiple (· = g) (· = declared b p x z) :=
  entails D multiple b (s := .bnode s) header ax
    (.step (t := .bnode t) (y := .iri y) first next left (.single second last right))

#print axioms Walk.covered
#print axioms value
#print axioms Walk.interpret
#print axioms predicate_iff
#print axioms goal_iff_declared
#print axioms declared_iff
#print axioms entails
#print axioms two
end L4Factoidal.OWL.RdfBased.ChainConclusion
