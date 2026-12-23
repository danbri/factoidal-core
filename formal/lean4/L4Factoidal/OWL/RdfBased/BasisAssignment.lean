/-
An assignment of resource names in an interpretation built from a
datatype basis. The facet space is the image of the specified facets,
so protected names suffice even when rdf:first has a nonempty extension.
-/
import L4Factoidal.OWL.RdfBased.AliasReduction
import L4Factoidal.OWL.RdfBased.Model.Basis

namespace L4Factoidal.OWL.RdfBased.BasisAssignment
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck
open AliasSearch (Plan blanks)

variable {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop}
    {i : RDF.Interp} {e : A → i.idom} {multiple : Bool} {xs : List Triple}

theorem stable (b : Model.Basis D P i e) {f : Rename.Change}
    (fac : Rename.FixesFacets D f) : Rename.Stable (b.parameters multiple) f := by
  intro _ _ u _ active
  obtain ⟨w,k,hw,_,v,hv,_⟩ := active
  exact fac w k hw u v hv

theorem witness (b : Model.Basis D P i e) (plan : Plan)
    {v : Vocabulary} {l : Assignment i}
    (base : Rdf2004.Interpretation D multiple v l (b.parameters multiple) e)
    (only : ∀ u d, D.map u = some d → u ∈ VocabularyTables.datatypeNames)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid D.syntaxRules)
    (holds : GraphDen.HoldsAll (Rename.rename i plan.change) (blanks i plan) (.ofList xs)) :
    ∃ q, Rdf2004.Satisfies D multiple (Rename.vocab D v) (Rename.assign l plan.change)
      q e (graph2004 xs hx) := by
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names only plan.change
  have model := Rename.interpretation base fix (stable b fac) fac
  refine ⟨_,model,?_⟩
  apply (model.rdf.toRdfs.toRdf.satisfies_project
    (compatible_resource hx (Rename.assign l plan.change))).mpr
  refine ⟨AliasSearch.covered D v hx well,?_⟩
  rw [project_resource]
  exact ⟨_,holds⟩

#print axioms stable
#print axioms witness
end L4Factoidal.OWL.RdfBased.BasisAssignment
