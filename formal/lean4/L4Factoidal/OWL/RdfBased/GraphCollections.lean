/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4 and 4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §0.3.

Collections are sets of graphs. Binary merges yield finite presentations
of collections, with fresh blank-node scopes. Which graphs are available
to the caller is independent of the interpretation of owl:imports.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Rdf2004
open L4Factoidal.RDF Spec2004
open RL (rdfType rdfsSubClassOf owlClass)
open VocabularyTables (owlOntology)

/-- A finite presentation of a collection. Each merge can use any
isomorphic representatives with disjoint blank-node scopes. A graph
can occur more than once when presenting the same set of premises. -/
inductive Merges : Collection → Graph2004 → Prop where
  | empty : Merges (fun _ => False) (fun _ => False)
  | single (g : Graph2004) : Merges (· = g) g
  | join {gs hs : Collection} {g h k : Graph2004}
      (left : Merges gs g) (right : Merges hs h) (merge : g.IsMerge h k) :
      Merges (fun x => gs x ∨ hs x) k

variable {A : Type} {d : Specification A} {multiple : Bool}
  {gs hs ks : Collection} {g h k : Graph2004}

theorem Merges.pair (merge : g.IsMerge h k) : Merges (fun x => x = g ∨ x = h) k :=
  .join (.single _) (.single _) merge

/-- A finite enumeration is evidence of finiteness only. Both its
order and any repeated documents disappear from the proposition. -/
theorem Merges.finite (xs : List Graph2004) :
    ∃ g, Merges (fun x => x ∈ xs) g := by
  induction xs with
  | nil =>
    simp only [List.not_mem_nil]
    exact ⟨_,.empty⟩
  | cons x xs ih =>
    obtain ⟨g,prev⟩ := ih
    simp only [List.mem_cons]
    exact ⟨_,.join (.single x) prev (Graph2004.merge_spec x g)⟩

/-- Fix the vocabulary, interpretation and literal assignment once.
Each member of the collection chooses its own blank-node assignment. -/
theorem Merges.satisfies {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
    (m : Merges gs g) : Spec2004.Satisfies v l g ↔ ∀ x, gs x → Spec2004.Satisfies v l x := by
  induction m with
  | empty => exact ⟨fun _ _ h => h.elim,fun _ => Spec2004.empty v l⟩
  | single => simp
  | join _ _ merge left right =>
    rw [merge.satisfies,left,right]
    exact ⟨fun both x mem => mem.elim (both.1 x) (both.2 x),
      fun all => ⟨fun x mem => all x (.inl mem),fun x mem => all x (.inr mem)⟩⟩

theorem Merges.consistent (m : Merges gs g) :
    Consistent d multiple (· = g) ↔ Consistent d multiple gs := by
  constructor
  · rintro ⟨v,i,l,p,e,sem,sat⟩
    exact ⟨v,i,l,p,e,sem,m.satisfies.mp (sat g rfl)⟩
  · rintro ⟨v,i,l,p,e,sem,sat⟩
    refine ⟨v,i,l,p,e,sem,?_⟩
    rintro _ rfl
    exact m.satisfies.mpr sat

theorem Merges.premise (m : Merges gs g) :
    Entails d multiple (· = g) hs ↔ Entails d multiple gs hs := by
  constructor
  · intro ent v i l p e sem sat
    apply ent v i l p e sem
    rintro _ rfl
    exact m.satisfies.mpr sat
  · exact fun ent v i l p e sem sat => ent v i l p e sem (m.satisfies.mp (sat g rfl))

theorem Merges.conclusion (m : Merges hs h) :
    Entails d multiple gs (· = h) ↔ Entails d multiple gs hs := by
  constructor
  · exact fun ent v i l p e sem sat => m.satisfies.mp (ent v i l p e sem sat _ rfl)
  · rintro ent v i l p e sem sat _ rfl
    exact m.satisfies.mpr (ent v i l p e sem sat)

/-- Changing grouping, order and multiplicity of a finite presentation
changes neither entailment question, even when blank labels overlap. -/
theorem Merges.entails (left : Merges gs g) (right : Merges hs h) :
    Entails d multiple (· = g) (· = h) ↔ Entails d multiple gs hs :=
  left.premise.trans right.conclusion

/-- Making more documents available preserves positive consequences.
It can remove countermodels and invalidate a consistency claim. -/
theorem Entails.more (ent : Entails d multiple gs ks) (incl : ∀ x, gs x → hs x) :
    Entails d multiple hs ks :=
  fun v i l p e sem sat => ent v i l p e sem (fun x mem => sat x (incl x mem))

theorem Consistent.fewer (sat : Consistent d multiple hs) (incl : ∀ x, gs x → hs x) :
    Consistent d multiple gs := by
  obtain ⟨v,i,l,p,e,sem,all⟩ := sat
  exact ⟨v,i,l,p,e,sem,fun x mem => all x (incl x mem)⟩

theorem Entails.statement {t : Statement} (source : gs g) (fact : g t) :
    Entails d multiple gs (· = Graph2004.singleton t) := by
  rintro v i l p e sem sat _ rfl
  apply (sat _ source).mono
  rintro _ rfl
  exact fact

/-- The next subclass inclusion can be in any available document.
No import resolution or assumption of disjoint IRI namespaces is used. -/
theorem Entails.inherit_type {x c u : WfIri}
    (prior : Entails d multiple gs (· = Graph2004.singleton ⟨.iri x,rdfType,.iri c⟩))
    (fromDoc : gs g) (sub : g ⟨.iri c,rdfsSubClassOf,.iri u⟩) :
    Entails d multiple gs (· = Graph2004.singleton ⟨.iri x,rdfType,.iri u⟩) := by
  rintro v i l p e sem sat _ rfl
  obtain ⟨named,a,typed⟩ := prior v i l p e sem sat _ rfl
  obtain ⟨cover,_,graph⟩ := sat _ fromDoc
  have names := (Vocabulary.covers_singleton _).mp named
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨names.1,names.2.1,(cover _ sub).2.2⟩,a,?_⟩
  rintro _ rfl
  exact ⟨(typed _ rfl).1,(sem.rdf.toRdfs.subClass _ _ (graph _ sub).2).2.2 _ (typed _ rfl).2⟩

/-- A subclass statement in another available graph constrains the
same interpretation. The conclusion can name the ontology by a blank.
No inference from an import IRI to the contents of a graph is used. -/
theorem subclass_across_graphs {doc a c u : WfIri} {b : BNodeId}
    (first : gs g) (second : gs h)
    (decl : g ⟨.iri doc,rdfType,.iri owlOntology⟩)
    (instanceOf : g ⟨.iri a,rdfType,.iri c⟩)
    (sub : h ⟨.iri c,rdfsSubClassOf,.iri u⟩)
    (cls : h ⟨.iri u,rdfType,.iri owlClass⟩)
    (shape : ∀ t, k t → t = ⟨.bnode b,rdfType,.iri owlOntology⟩ ∨
      t = ⟨.iri a,rdfType,.iri u⟩ ∨ t = ⟨.iri u,rdfType,.iri owlClass⟩) :
    Entails d multiple gs (· = k) := by
  rintro v i l p e sem sat _ rfl
  obtain ⟨cg,_,left⟩ := sat g first
  obtain ⟨ch,_,right⟩ := sat h second
  constructor
  · intro t ht
    rcases shape t ht with rfl | rfl | rfl
    · exact ⟨trivial,(cg _ decl).2⟩
    · exact ⟨(cg _ instanceOf).1,(cg _ instanceOf).2.1,(ch _ cls).1⟩
    · exact ch _ cls
  · refine ⟨fun _ => i.iIri doc,?_⟩
    intro t ht
    rcases shape t ht with rfl | rfl | rfl
    · exact left _ decl
    · exact ⟨(left _ instanceOf).1,
        (sem.rdf.toRdfs.subClass _ _ (right _ sub).2).2.2 _ (left _ instanceOf).2⟩
    · exact right _ cls

#print axioms Merges.pair
#print axioms Merges.finite
#print axioms Merges.satisfies
#print axioms Merges.consistent
#print axioms Merges.premise
#print axioms Merges.conclusion
#print axioms Merges.entails
#print axioms Entails.more
#print axioms Consistent.fewer
#print axioms Entails.statement
#print axioms Entails.inherit_type
#print axioms subclass_across_graphs
end L4Factoidal.OWL.RdfBased.Rdf2004
