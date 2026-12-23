/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.3 and Tables 5.2, 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §§1.4–1.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

An anonymous ontology declaration asks for a member of IX. Its blank
node can be assigned independently when it is fresh in the rest of
the graph. Equivalent class extensions separately imply the exchanged
instance statements, with no condition on whether IX is inhabited.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.OntologyHeader
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)

/-- Nonemptiness of the extension IX in §4.4. -/
def HasOntology (i : RDF.Interp) : Prop := ∃ x, TypeOf i x owlOntology

def anonymous (b : BNodeId) : Graph2004 :=
  Graph2004.singleton ⟨.bnode b,rdfType,.iri owlOntology⟩

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
    {embed : A → i.idom} {g : Graph2004}

/-- Model-theoretic equivalence.
Says: an anonymous ontology declaration is true exactly when IX has a member.
Does not say: an ontology must have a name in the vocabulary. -/
theorem anonymous_iff (sem : Rdf2004.Interpretation D multiple v l p embed) (b : BNodeId) :
    Spec2004.Satisfies v l (anonymous b) ↔ HasOntology i := by
  constructor
  · rintro ⟨_,a,holds⟩
    exact ⟨a b,(holds ⟨.bnode b,rdfType,.iri owlOntology⟩ rfl).2⟩
  · rintro ⟨x,hx⟩
    have pred := sem.rdf.names rdfType (.inl (by decide))
    have obj := sem.names.1 owlOntology (by unfold Names.owl; decide +kernel)
    refine ⟨(Vocabulary.covers_singleton _).mpr ⟨trivial,pred,obj⟩,fun _ => x,?_⟩
    rintro t (eq : t = ⟨.bnode b,rdfType,.iri owlOntology⟩)
    subst t
    exact ⟨sem.rdf.properties _ _ _ hx,hx⟩

/-- Model-theoretic equivalence.
Says: a fresh header adds exactly one existential requirement to any graph.
Does not say: a blank node shared with the graph can be assigned independently. -/
theorem adjoin_iff (sem : Rdf2004.Interpretation D multiple v l p embed)
    {b : BNodeId} (fresh : ¬ g.Uses b) :
    Spec2004.Satisfies v l ((anonymous b).union g) ↔
      HasOntology i ∧ Spec2004.Satisfies v l g := by
  have apart : (anonymous b).Apart g := by
    rintro n ⟨t,eq,use⟩ used
    change t = ⟨.bnode b,rdfType,.iri owlOntology⟩ at eq
    subst t
    have same : b = n := by simpa [Statement.Uses] using use
    exact fresh (same.symm ▸ used)
  exact apart.satisfies_union.trans (and_congr (anonymous_iff sem b) Iff.rfl)

/-- The exchanged type assertions for x in c and y in d, together with
the universal memberships and the class declarations. -/
def typeTransfers (c d x y : WfIri) : Graph2004 := fun t =>
  t = ⟨.iri y,rdfType,.iri c⟩ ∨ t = ⟨.iri y,rdfType,.iri owlThing⟩ ∨
  t = ⟨.iri x,rdfType,.iri d⟩ ∨ t = ⟨.iri x,rdfType,.iri owlThing⟩ ∨
  t = ⟨.iri c,rdfType,.iri owlClass⟩ ∨ t = ⟨.iri d,rdfType,.iri owlClass⟩

variable {c d x y : WfIri}

/-- Semantic consequence.
Says: equivalence and two instance assertions suffice for all six type assertions.
Does not say: equal class extensions force equal class denotations. -/
theorem equivalent (sem : Rdf2004.Interpretation D multiple v l p embed)
    (sat : Spec2004.Satisfies v l g)
    (eq : g ⟨.iri c,owlEquivalentClass,.iri d⟩)
    (left : g ⟨.iri x,rdfType,.iri c⟩) (right : g ⟨.iri y,rdfType,.iri d⟩) :
    Spec2004.Satisfies v l (typeTransfers c d x y) := by
  obtain ⟨cover,a,holds⟩ := sat
  have lx := cover _ left
  have ry := cover _ right
  have cls := sem.names.1 owlClass (by unfold Names.owl; decide +kernel)
  have top := sem.names.1 owlThing (by unfold Names.owl; decide +kernel)
  obtain ⟨hc,hd,same⟩ :=
    (sem.tables.relations.equivalentClass (i.iIri c) (i.iIri d)).mp (holds _ eq).2
  have classes := sem.tables.vocabulary.classes
  have types := (holds _ left).1
  refine ⟨?_,a,?_⟩
  · intro t mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ry.1,ry.2.1,lx.2.2⟩
    · exact ⟨ry.1,ry.2.1,top⟩
    · exact ⟨lx.1,lx.2.1,ry.2.2⟩
    · exact ⟨lx.1,lx.2.1,top⟩
    · exact ⟨lx.2.2,lx.2.1,cls⟩
    · exact ⟨ry.2.2,ry.2.1,cls⟩
  · intro t mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨types,(same _).mpr (holds _ right).2⟩
    · exact ⟨types,classes.thing.2 _⟩
    · exact ⟨types,(same _).mp (holds _ left).2⟩
    · exact ⟨types,classes.thing.2 _⟩
    · exact ⟨types,(classes.cls.2 _).mpr hc⟩
    · exact ⟨types,(classes.cls.2 _).mpr hd⟩

/-- Model-theoretic equivalence.
Says: in each such premise model, IX being inhabited decides the whole enlarged goal.
Does not say: every premise model agrees on this requirement. -/
theorem equivalent_with_header (sem : Rdf2004.Interpretation D multiple v l p embed)
    (sat : Spec2004.Satisfies v l g)
    (eq : g ⟨.iri c,owlEquivalentClass,.iri d⟩)
    (left : g ⟨.iri x,rdfType,.iri c⟩) (right : g ⟨.iri y,rdfType,.iri d⟩)
    (b : BNodeId) :
    Spec2004.Satisfies v l ((anonymous b).union (typeTransfers c d x y)) ↔ HasOntology i := by
  have fresh : ¬ (typeTransfers c d x y).Uses b := by
    rintro ⟨t,mem,use⟩
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Statement.Uses] at use
  exact (adjoin_iff sem fresh).trans
    ⟨And.left,fun h => ⟨h,equivalent sem sat eq left right⟩⟩

#print axioms anonymous_iff
#print axioms adjoin_iff
#print axioms equivalent
#print axioms equivalent_with_header
end L4Factoidal.OWL.RdfBased.OntologyHeader
