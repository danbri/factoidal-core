/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.1–4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

For a checked assignment on a graph omitting rdf:first, reduce the
model question to existence of an interpretation of the same datatype
map. The map uses just the standard names. Its meanings are parameters.
The reduction applies independently to each tuple mode and RDF reading.
-/
import L4Factoidal.OWL.RdfBased.AliasModel
import L4Factoidal.OWL.RdfBased.FirstOmissionCheck

namespace L4Factoidal.OWL.RdfBased.AliasReduction
open L4Factoidal.RDF Spec2004 RL Rename SharedRestrictionCheck
open VocabularyTables (datatypeNames facetNames)
open AliasSearch (Plan blanks)

variable {A : Type} {D : Rdf2004.Specification A} {i : RDF.Interp} {p : Parameters i}
  {plan : Plan} {xs ys : List Triple}

/-- Standard datatype and facet names are protected, independently
of the fresh names chosen by the search. -/
theorem protected_names (only : ∀ u d, D.map u = some d → u ∈ datatypeNames)
    (f : Change) : Fixes D f ∧ FixesFacets D f := by
  constructor
  · intro u d entry
    apply fixed_target
    apply List.all_eq_true.mp (show datatypeNames.all protectedName = true by decide +kernel)
    cases eq : D.map u with
    | none =>
      rw [(D.entries u).mpr eq] at entry
      contradiction
    | some e => exact only u e eq
  · intro u d entry w x active
    apply fixed_target
    apply List.all_eq_true.mp (show facetNames.all protectedName = true by decide +kernel)
    have standard := only u d entry
    obtain ⟨e,he,agree⟩ := D.standard u standard
    rw [entry] at he
    cases he
    exact D.ref.facets u standard w x ((agree.2.2.1 w x).mp active)

private def change (plan : Plan) : Change := ⟨plan.names,true⟩

private theorem same (plan : Plan) {u : WfIri} (ne : u ≠ rdfFirst) :
    target (change plan) u = target plan.change u := by
  simp [target,ne,change,AliasSearch.Plan.change]

/-- Assign rdf:first to the empty object property. This removes the
need for additional stability conditions on auxiliary facet spaces.
The premise still uses exactly the checked denotations. -/
private theorem holds (hx : resourceOnly xs = true)
    (absent : xs.all FirstOmission.absent = true)
    (all : GraphDen.HoldsAll (rename i plan.change) (blanks i plan) (.ofList xs)) :
    GraphDen.HoldsAll (rename i (change plan)) (blanks i plan) (.ofList xs) := by
  rintro ⟨s,q,o⟩ ht
  have original := all _ ht
  have resource := List.all_eq_true.mp hx _ ht
  have avoids := List.all_eq_true.mp absent _ ht
  simp only [FirstOmission.absent,decide_eq_true_eq] at avoids
  obtain ⟨hs,hq,ho⟩ := avoids
  have subj : denotSubject (rename i (change plan)) (blanks i plan) s =
      denotSubject (rename i plan.change) (blanks i plan) s := by
    cases s with
    | iri u => exact congrArg i.iIri (same plan (fun eq => hs (congrArg Subject.iri eq)))
    | bnode => rfl
  have obj : denotTerm (rename i (change plan)) (blanks i plan) o =
      denotTerm (rename i plan.change) (blanks i plan) o := by
    cases o with
    | iri u => exact congrArg i.iIri (same plan (fun eq => ho (congrArg Term.iri eq)))
    | bnode => rfl
    | literal | tripleTerm => contradiction
  change i.iext (i.iIri (target (change plan) q))
    (denotSubject (rename i (change plan)) (blanks i plan) s)
    (denotTerm (rename i (change plan)) (blanks i plan) o)
  rw [subj,obj,same plan hq]
  exact original

/-- A single assignment must satisfy the full graph in the given model.
The source of the assignment is immaterial. In particular some triples
may already hold for every resource of this particular model. -/
theorem witness {v : Vocabulary} {l : Assignment i} {embed : A → i.idom}
    {multiple : Bool} (base : Rdf2004.Interpretation D multiple v l p embed)
    (only : ∀ u d, D.map u = some d → u ∈ datatypeNames)
    (hx : resourceOnly xs = true) (valid : (graph2004 xs hx).Valid D.syntaxRules)
    (absent : xs.all FirstOmission.absent = true)
    (all : GraphDen.HoldsAll (rename i plan.change) (blanks i plan) (.ofList xs)) :
    ∃ q, Rdf2004.Satisfies D multiple (vocab D v) (assign l ⟨plan.names,true⟩)
      q embed (graph2004 xs hx) := by
  obtain ⟨fix,fac⟩ := protected_names only (change plan)
  have stable : Stable p (change plan) := by intro eq; contradiction
  have model := interpretation base fix stable fac
  refine ⟨_,model,?_⟩
  apply (model.rdf.toRdfs.toRdf.satisfies_project
    (compatible_resource hx (assign l (change plan)))).mpr
  refine ⟨AliasSearch.covered D v hx valid,?_⟩
  rw [project_resource]
  exact ⟨blanks i plan,holds hx absent all⟩

theorem of_assignment {v : Vocabulary} {l : Assignment i} {embed : A → i.idom}
    {multiple : Bool} (base : Rdf2004.Interpretation D multiple v l p embed)
    (only : ∀ u d, D.map u = some d → u ∈ datatypeNames)
    (hx : resourceOnly xs = true) (valid : (graph2004 xs hx).Valid D.syntaxRules)
    (absent : xs.all FirstOmission.absent = true)
    (all : GraphDen.HoldsAll (rename i plan.change) (blanks i plan) (.ofList xs)) :
    Rdf2004.Consistent D multiple (· = graph2004 xs hx) := by
  obtain ⟨q,sat⟩ := witness (plan := plan) base only hx valid absent all
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,q,_,sat⟩

#print axioms witness

/-- A successful assignment reduces consistency to the empty
collection at the very same parameters. Neither direction supplies
an unconditional model of the standard datatype meanings. -/
theorem consistent_iff (only : ∀ u d, D.map u = some d → u ∈ datatypeNames)
    (multiple : Bool) (hx : resourceOnly xs = true)
    (valid : (graph2004 xs hx).Valid D.syntaxRules)
    (absent : xs.all FirstOmission.absent = true) (found : AliasSearch.find xs = some plan) :
    Rdf2004.Consistent D multiple (· = graph2004 xs hx) ↔
      Rdf2004.Consistent D multiple (fun _ => False) := by
  constructor
  · rintro ⟨v,i,l,p,embed,model,_⟩
    exact ⟨v,i,l,p,embed,model,fun _ h => h.elim⟩
  · rintro ⟨v,i,l,p,embed,base,_⟩
    exact of_assignment (plan := plan) base only hx valid absent
      (AliasSearch.holds base.tables hx (AliasSearch.accepted found))

/-- If the conclusion needs an rdf:first edge, a countermodel
exists precisely when the empty collection has a model. -/
theorem nonentailment_iff (only : ∀ u d, D.map u = some d → u ∈ datatypeNames)
    (multiple : Bool) (hx : resourceOnly xs = true) (hy : resourceOnly ys = true)
    (valid : (graph2004 xs hx).Valid D.syntaxRules)
    (conflict : FirstOmission.check xs ys = true) (found : AliasSearch.find xs = some plan) :
    (¬ Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy)) ↔
      Rdf2004.Consistent D multiple (fun _ => False) := by
  constructor
  · intro notEntails
    apply Classical.byContradiction
    intro empty
    apply notEntails
    intro v i l p embed model
    exact (empty ⟨v,i,l,p,embed,model,fun _ h => h.elim⟩).elim
  · intro empty entails
    have absent := (Bool.and_eq_true_iff.mp conflict).1
    have sat := (consistent_iff only multiple hx valid absent found).mpr empty
    exact FirstOmission.conflict hx hy conflict (FirstOmission.standard only) multiple ⟨sat,entails⟩

#print axioms protected_names
#print axioms of_assignment
#print axioms consistent_iff
#print axioms nonentailment_iff
end L4Factoidal.OWL.RdfBased.AliasReduction
