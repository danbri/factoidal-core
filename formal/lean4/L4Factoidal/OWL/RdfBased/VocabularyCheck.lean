/-
Universal consequences of OWL 2 RDF-Based Semantics (2012),
Tables 5.1–5.5, 5.8–5.9, 5.12–5.13 and the required vocabulary in §3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

All interpretations of the selected datatype map satisfy the checked
facts. For existential goals this client tries a constant assignment
to every blank node. It does not assume existence of any interpretation
or that arbitrary classes have an OWL syntax description in each model.
-/
import L4Factoidal.OWL.RdfBased.SharedRestrictionTransfer
import L4Factoidal.OWL.RdfBased.AliasFacts

namespace L4Factoidal.OWL.RdfBased.VocabularyCheck
open L4Factoidal.RDF Spec2004 RL VocabularyTables
open SharedRestrictionCheck (resourceOnly graph2004)

/-! ## Facts with semantic justifications -/

private structure Fact where
  s : WfIri
  p : WfIri
  o : WfIri
  holds : ∀ {i : RDF.Interp} {params : Parameters i}, SemanticTables i params →
    i.iext (i.iIri p) (i.iIri s) (i.iIri o)

private def typed (u k : WfIri)
    (proof : ∀ {i : RDF.Interp}, Properties i → Member i u k) : Fact :=
  ⟨u,rdfType,k,fun h => proof h.vocabulary.properties⟩

/-- Three version properties are in both classes. The ontology
property condition alone does not imply annotation membership. -/
private def properties : List Fact :=
  [ typed owlBackwardCompatibleWith owlAnnotationProperty (fun h => h.backwardCompatibleWith.2),
    typed owlIncompatibleWith owlAnnotationProperty (fun h => h.incompatibleWith.2),
    typed owlPriorVersion owlAnnotationProperty (fun h => h.priorVersion.2),
    typed rdfsComment owlAnnotationProperty (fun h => h.comment.1),
    typed rdfsLabel owlAnnotationProperty (fun h => h.label.1),
    typed rdfsIsDefinedBy owlAnnotationProperty (fun h => h.isDefinedBy.1),
    typed rdfsSeeAlso owlAnnotationProperty (fun h => h.seeAlso.1),
    typed owlDeprecated owlAnnotationProperty (fun h => h.deprecated.1),
    typed owlVersionInfo owlAnnotationProperty (fun h => h.versionInfo.1),
    typed owlBackwardCompatibleWith owlOntologyProperty (fun h => h.backwardCompatibleWith.1.1),
    typed owlIncompatibleWith owlOntologyProperty (fun h => h.incompatibleWith.1.1),
    typed owlPriorVersion owlOntologyProperty (fun h => h.priorVersion.1.1),
    typed owlImports owlOntologyProperty (fun h => h.imports.1),
    typed owlVersionIRI owlOntologyProperty (fun h => h.versionIRI.1) ]

/-- A sequence of zero operands needs no comprehension hypothesis.
Its head already exists, and the appropriate class is named. -/
private def emptyExpressions : List Fact :=
  [ ⟨owlNothing,owlOneOf,rdfNil,fun h =>
      (h.boolean.oneOf_nil _).mpr h.vocabulary.classes.nothing⟩,
    ⟨owlNothing,owlUnionOf,rdfNil,fun h =>
      (h.boolean.union_nil _).mpr h.vocabulary.classes.nothing⟩,
    ⟨owlThing,owlIntersectionOf,rdfNil,fun h =>
      (h.boolean.intersection_nil _).mpr h.vocabulary.classes.thing⟩,
    ⟨owlNothing,owlEquivalentClass,owlNothing,fun h =>
      (h.relations.equivalentClass _ _).mpr
        ⟨h.vocabulary.classes.nothing.1,h.vocabulary.classes.nothing.1,fun _ => Iff.rfl⟩⟩,
    ⟨owlNothing,rdfType,RDFS.rdfsClass,fun h => h.vocabulary.classes.nothing.1⟩ ]

private def known (u : WfIri) : Bool :=
  rdfNames.contains u || rdfsNames.contains u || Names.owlNames.contains u ||
    datatypeNames.contains u || facetNames.contains u

private def asserted (s q u : WfIri) : Bool :=
  known s && known q && known u &&
    ((q == rdfType && u == rdfsDatatype && datatypeNames.contains s) ||
     (q == rdfType && u == owlDatatypeProperty && facetNames.contains s) ||
     AliasFacts.extended.contains ⟨.iri s,q,.iri u⟩ ||
     (properties ++ emptyExpressions).any fun f => f.s == s && f.p == q && f.o == u)

/-! ## Whole conclusions -/

private def resolve (w : WfIri) : Subject → WfIri
  | .iri u => u
  | .bnode _ => w

private def atName (w : WfIri) (t : Triple) : Bool :=
  match t.o with
  | .iri u => asserted (resolve w t.s) t.p u
  | .bnode _ => asserted (resolve w t.s) t.p w
  | _ => false

private def ground (t : Triple) : Bool :=
  match t.s, t.o with
  | .iri s, .iri u => asserted s t.p u
  | _, _ => false

/-- Try one assignment for the whole graph, never a separate witness
for each use of a blank label. Ground claims are independent of w. -/
def check (ys : List Triple) : Bool :=
  [owlNothing,owlThing].any fun w => ys.all (atName w)

/-- Alternatively, preserve the assignment of an existing premise
while adding only ground facts. For example the premise can witness
a nonempty ontology class, which is not required by Table 5.2. -/
def fromPremise (xs ys : List Triple) : Bool :=
  check ys || (ys.any ground && ys.all fun t => ground t || decide (t ∈ xs))

theorem check_congr {ys ys' : List Triple} (same : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check ys = check ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.any_eq_true,List.all_eq_true,same]

theorem fromPremise_congr {xs xs' ys ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    fromPremise xs ys = fromPremise xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [fromPremise,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    decide_eq_true_eq,check_congr goal,source,goal]

/-! ## Vocabulary coverage and truth -/

section
variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
  {i : RDF.Interp} {l : Assignment i} {v : Vocabulary} {p : Parameters i} {embed : A → i.idom}
  (sem : Rdf2004.Interpretation D multiple v l p embed)
include sem

private theorem covered {u : WfIri} (hit : known u = true) : v.iri u := by
  simp only [known,Bool.or_eq_true,List.contains_iff_mem] at hit
  rcases hit with (((rdf | rdfs) | owl) | dt) | facet
  · exact sem.rdf.toRdfs.names _ (.inl rdf)
  · exact sem.rdf.toRdfs.schemaNames _ rdfs
  · exact sem.names.1 _ owl
  · exact sem.names.2.1 _ dt
  · exact sem.names.2.2 _ facet

private theorem fact {s q u : WfIri} (hit : asserted s q u = true) :
    v.iri s ∧ v.iri q ∧ v.iri u ∧ TypeOf i (i.iIri q) RDFS.rdfProperty ∧
      i.iext (i.iIri q) (i.iIri s) (i.iIri u) := by
  simp only [asserted,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
    List.any_eq_true] at hit
  obtain ⟨⟨⟨hs,hq⟩,hu⟩,hit⟩ := hit
  have edge : i.iext (i.iIri q) (i.iIri s) (i.iIri u) := by
    rcases hit with ((⟨⟨rfl,rfl⟩,dt⟩ | ⟨⟨rfl,rfl⟩,ft⟩) | old) | ⟨f,_,⟨rfl,rfl⟩,rfl⟩
    · exact sem.tables.vocabulary.datatypes _ dt
    · exact sem.tables.vocabulary.facets _ ft
    · exact AliasFacts.soundExtended sem.tables (fun _ => i.idomWit) _ old
    · exact f.holds sem.tables
  exact ⟨covered sem hs,covered sem hq,covered sem hu,sem.rdf.toRdfs.properties _ _ _ edge,edge⟩

private theorem atName_sound (w : WfIri) {t : Statement} {ok : t.o.Projectable}
    (hit : atName w (t.project ok) = true) :
    v.CoversStatement t ∧ Holds l (fun _ => i.iIri w) t := by
  obtain ⟨s,q,u⟩ := t
  cases u with
  | iri u =>
    obtain ⟨sub,pred,obj,ip,edge⟩ := fact sem (s := resolve w s) (q := q) (u := u) hit
    cases s
    · exact ⟨⟨sub,pred,obj⟩,ip,edge⟩
    · exact ⟨⟨trivial,pred,obj⟩,ip,edge⟩
  | bnode b =>
    obtain ⟨sub,pred,_,ip,edge⟩ := fact sem (s := resolve w s) (q := q) (u := w) hit
    cases s
    · exact ⟨⟨sub,pred,trivial⟩,ip,edge⟩
    · exact ⟨⟨trivial,pred,trivial⟩,ip,edge⟩
  | plain x => obtain ⟨_,_|_⟩ := x <;> contradiction
  | typed => contradiction

private theorem ground_sound (α : BnodeAssignment i.idom) {t : Statement} {ok : t.o.Projectable}
    (hit : ground (t.project ok) = true) : v.CoversStatement t ∧ Holds l α t := by
  obtain ⟨s,q,u⟩ := t
  cases s with
  | bnode => contradiction
  | iri s =>
    cases u with
    | iri u =>
      obtain ⟨sub,pred,obj,ip,edge⟩ := fact sem (s := s) (q := q) (u := u) hit
      exact ⟨⟨sub,pred,obj⟩,ip,edge⟩
    | bnode | typed => contradiction
    | plain x => obtain ⟨_,_|_⟩ := x <;> contradiction

end

variable {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
  {xs ys : List Triple}

theorem sound {gs : Spec2004.Collection} (ok : check ys = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple gs (· = graph2004 ys hy) := by
  simp only [check,List.any_eq_true,List.all_eq_true] at ok
  obtain ⟨w,_,all⟩ := ok
  rintro v i l p embed sem _ _ rfl
  have each (t : Statement) (ht : graph2004 ys hy t) :
      v.CoversStatement t ∧ Holds l (fun _ => i.iIri w) t := by
    obtain ⟨pr,mem⟩ := ht
    exact atName_sound sem w (ok := pr) (all _ mem)
  exact ⟨fun t ht => (each t ht).1,_,fun t ht => (each t ht).2⟩

theorem fromPremise_sound (ok : fromPremise xs ys = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  simp only [fromPremise,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at ok
  rcases ok with independent | ⟨_,all⟩
  · exact sound D multiple independent hy
  rintro v i l p embed sem premise _ rfl
  obtain ⟨cover,α,sat⟩ := premise _ rfl
  have each (t : Statement) (ht : graph2004 ys hy t) : v.CoversStatement t ∧ Holds l α t := by
    obtain ⟨pr,mem⟩ := ht
    rcases all _ mem with fresh | copy
    · exact ground_sound sem α (ok := pr) fresh
    · have old : graph2004 xs hx t := ⟨pr,of_decide_eq_true copy⟩
      exact ⟨cover _ old,sat _ old⟩
  exact ⟨fun t ht => (each t ht).1,α,fun t ht => (each t ht).2⟩

#print axioms check_congr
#print axioms fromPremise_congr
#print axioms sound
#print axioms fromPremise_sound
end L4Factoidal.OWL.RdfBased.VocabularyCheck
