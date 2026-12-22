/-
Regression controls for RDF Semantics (2004), §§3.2, 4.4 and 6.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
-/
import L4Factoidal.RDF.Spec2004Entailment

namespace L4Factoidal.RDF.Spec2004.EntailmentTests
open L4Factoidal.RDFS

private def emptyGraph : Graph2004 := fun _ => False
private def typeProperty := Graph2004.singleton ⟨.iri rdfType,rdfType,.iri rdfProperty⟩
private def typeResource := Graph2004.singleton ⟨.iri rdfType,rdfType,.iri rdfsResource⟩

variable (σ : Syntax) (canonical : String → Prop)

/-- The example immediately after §3.2. -/
theorem rdf_axiom : Entails σ (rdf canonical) (· = emptyGraph) typeProperty := by
  rintro v i l _ ⟨_,_,_,sem⟩ _
  have u := sem.names rdfType (.inl (by decide))
  have property := sem.names rdfProperty (.inl (by decide))
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨u,u,property⟩,fun _ => i.idomWit,?_⟩
  intro t ht
  cases (show t = (⟨.iri rdfType,rdfType,.iri rdfProperty⟩ : Statement) from ht)
  obtain ⟨a,all⟩ := sem.axioms
  have edge : TypeOf i (i.iIri rdfType) rdfProperty :=
    all _ ((mem_rdfAxioms rdfType rdfType rdfProperty).mpr (.inl (by decide)))
  exact ⟨edge,edge⟩

private def unitModel : Interp where
  idom := Unit
  idomWit := ()
  iIri _ := ()
  iLit _ := ()
  iTt _ _ _ := ()
  iext _ _ _ := True

private def values : Assignment unitModel where
  plain _ := ()
  typed _ := ()

theorem not_simple : ¬ SimpleEntails σ (· = emptyGraph) typeProperty := by
  let v : Vocabulary := ⟨fun _ => False,fun _ => False,fun _ => False⟩
  have valid : v.Valid σ := ⟨fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
  have sem : Simple v values (fun _ => True) (fun _ => True) (fun _ => True) :=
    ⟨⟨(),trivial⟩,fun _ _ => .inl trivial,fun _ _ => trivial,fun _ _ => trivial,
      fun _ _ => trivial,fun _ _ h => h.elim,fun _ _ _ _ => ⟨trivial,trivial,trivial⟩⟩
  intro ent
  have sat := ent v unitModel values _ _ _ valid sem (by rintro _ rfl; exact sem.empty)
  exact (sat.1 _ rfl).2.1

/-- The conditional in §4.4 needs the subject URI to be in the
vocabulary. rdf:type is always included. -/
theorem rdfs_resource : Entails σ (rdfs canonical) (· = emptyGraph) typeResource := by
  rintro v i l _ ⟨_,_,sem⟩ _
  have u := sem.names rdfType (.inl (by decide))
  have resource := sem.schemaNames rdfsResource (by unfold rdfsVocabulary; decide)
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨u,u,resource⟩,fun _ => i.idomWit,?_⟩
  intro t ht
  cases (show t = (⟨.iri rdfType,rdfType,.iri rdfsResource⟩ : Statement) from ht)
  have edge := sem.resource (i.iIri rdfType)
  exact ⟨sem.properties _ _ _ edge,edge⟩

/-- The reverse implication need not hold. An RDF interpretation is
free to omit the RDFS vocabulary. No XML names occur as typed literals. -/
theorem not_rdf (validNames : ∀ u, rdfVocabulary u → σ.Reference u) :
    ¬ Entails σ (rdf canonical) (· = emptyGraph) typeResource := by
  let v : Vocabulary := ⟨rdfVocabulary,fun _ => False,fun _ => False⟩
  have valid : v.Valid σ := ⟨validNames,fun _ h => h.elim,fun _ h => h.elim⟩
  have sem : Rdf v values (fun _ => True) (fun _ => none) := {
    names _ h := h
    properties _ _ _ _ := trivial
    plain _ _ := trivial
    distinct _ _ h := h.elim
    xmlInjective _ _ _ h := h.elim
    xmlNotString _ _ _ h := h.elim
    wellTyped _ h := h.elim
    illTyped _ h := h.elim
    axioms := ⟨fun _ => (),fun _ _ => trivial⟩ }
  intro ent
  have sat := ent v unitModel values valid ⟨_,_,fun _ h => h.elim,sem⟩
    (by rintro _ rfl; exact empty _ _)
  have miss : ¬ rdfVocabulary rdfsResource := by
    rintro (h | ⟨s,eq,_⟩)
    · exact (by decide : rdfsResource ∉ rdfNames) h
    · have eq' := congrArg (fun w : String => w.toList.take 40) eq
      change rdfsResource.val.toList.take 40 = ((rdfNamespace ++ "_") ++ s).toList.take 40 at eq'
      rw [String.toList_append,List.take_append_of_le_length (by decide)] at eq'
      exact (by decide : rdfsResource.val.toList.take 40 ≠ (rdfNamespace ++ "_").toList.take 40) eq'
  exact miss (sat.1 _ rfl).2.2

#print axioms rdf_axiom
#print axioms not_simple
#print axioms rdfs_resource
#print axioms not_rdf
end L4Factoidal.RDF.Spec2004.EntailmentTests
