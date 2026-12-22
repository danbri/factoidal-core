/-
Constructing models from checked ground facts. These implications
need an interpretation of the supplied datatype map. Existence of
such an interpretation does not follow from an empty search result.

OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5.
-/
import L4Factoidal.OWL.RdfBased.AliasSearch
import L4Factoidal.OWL.RdfBased.RenameModel

namespace L4Factoidal.OWL.RdfBased.AliasSearch
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {v : Vocabulary}
    {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {embed : A → i.idom}
    {plan : Plan} {xs ys : List Triple}

def blanks (i : RDF.Interp) (plan : Plan) : BnodeAssignment i.idom :=
  fun b => i.iIri (plan.blanks b)

private theorem holdsOfFacts {facts : List Triple} (hx : resourceOnly xs = true)
    (sound : GraphDen.HoldsAll i (blanks i plan) (.ofList facts))
    (checked : (xs.all fun t => decide (ground plan t ∈ facts)) = true) :
    GraphDen.HoldsAll (Rename.rename i plan.change) (blanks i plan) (.ofList xs) := by
  intro t ht
  have hit : ground plan t ∈ facts :=
    of_decide_eq_true (List.all_eq_true.mp checked t ht)
  have given := sound _ hit
  have ok := List.all_eq_true.mp hx t ht
  obtain ⟨s,q,o⟩ := t
  cases o with
  | iri | bnode => cases s <;> exact given
  | literal | tripleTerm => contradiction

/-- One choice of denotations and one assignment suffice for all
triples, including repeated uses in different syntactic roles. -/
theorem holds (h : SemanticTables i p) (hx : resourceOnly xs = true)
    (checked : accepts plan xs = true) :
    GraphDen.HoldsAll (Rename.rename i plan.change) (blanks i plan) (.ofList xs) :=
  holdsOfFacts hx (AliasFacts.sound h _) checked

/-- Empty-class aliases require no additional semantic hypotheses. -/
theorem holdsExtended (h : SemanticTables i p) (hx : resourceOnly xs = true)
    (checked : acceptsExtended plan xs = true) :
    GraphDen.HoldsAll (Rename.rename i plan.change) (blanks i plan) (.ofList xs) :=
  holdsOfFacts hx (AliasFacts.soundExtended h _) checked

theorem covered (D : Rdf2004.Specification A) (v : Vocabulary)
    (hx : resourceOnly xs = true) (valid : (graph2004 xs hx).Valid D.syntaxRules) :
    (Rename.vocab D v).Covers (graph2004 xs hx) := by
  apply Vocabulary.covers_iff.mpr
  refine ⟨valid.1,?_,?_⟩
  · rintro l ⟨⟨s,q,o⟩,⟨proj,mem⟩,rfl⟩
    have ok := List.all_eq_true.mp hx _ mem
    obtain ⟨_,_ | _⟩ := l <;> contradiction
  · rintro _ ⟨⟨s,q,o⟩,⟨proj,mem⟩,rfl⟩
    have ok := List.all_eq_true.mp hx _ mem
    contradiction

theorem satisfies (base : Rdf2004.Interpretation D multiple v l p embed)
    (fix : Rename.Fixes D plan.change) (ok : Rename.Stable p plan.change)
    (hx : resourceOnly xs = true) (valid : (graph2004 xs hx).Valid D.syntaxRules)
    (checked : accepts plan xs = true) :
    Rdf2004.Satisfies D multiple (Rename.vocab D v) (Rename.assign l plan.change)
      (Rename.params ok) embed (graph2004 xs hx) := by
  have fac : Rename.FixesFacets D plan.change := by
    intro u d name w x active
    exact ok rfl _ w (embed x) ((base.values.space u d name w _).mpr ⟨x,active,rfl⟩)
  have model := Rename.interpretation base fix ok fac
  refine ⟨model,?_⟩
  apply (model.rdf.toRdfs.toRdf.satisfies_project
    (compatible_resource hx (Rename.assign l plan.change))).mpr
  refine ⟨covered D v hx valid,?_⟩
  rw [project_resource]
  exact ⟨blanks i plan,holds base.tables hx checked⟩

theorem consistent (base : Rdf2004.Interpretation D multiple v l p embed)
    (fix : Rename.Fixes D plan.change) (ok : Rename.Stable p plan.change)
    (hx : resourceOnly xs = true) (valid : (graph2004 xs hx).Valid D.syntaxRules)
    (found : find xs = some plan) :
    Rdf2004.Consistent D multiple (· = graph2004 xs hx) :=
  Rdf2004.consistent_singleton.mpr
    ⟨_,_,_,_,_,satisfies base fix ok hx valid (accepted found)⟩

/-- A single required edge of an empty predicate prevents every
possible blank-node assignment from satisfying the goal. -/
theorem countermodel (base : Rdf2004.Interpretation D multiple v l p embed)
    (fix : Rename.Fixes D plan.change) (ok : Rename.Stable p plan.change)
    (hx : resourceOnly xs = true) (valid : (graph2004 xs hx).Valid D.syntaxRules)
    (found : find xs = some plan) (hy : resourceOnly ys = true)
    (missing : ∃ t ∈ ys, ∀ a b, ¬ i.iext (i.iIri (Rename.target plan.change t.p)) a b) :
    ¬ Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  intro ent
  obtain ⟨model,sat⟩ := satisfies base fix ok hx valid (accepted found)
  have result := ent _ _ _ _ _ model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project
    (compatible_resource hy (Rename.assign l plan.change))).mp result).2
  rw [project_resource] at sol
  obtain ⟨α,hα⟩ := sol
  obtain ⟨t,mem,absent⟩ := missing
  exact absent _ _ (hα t mem)

#print axioms holds
#print axioms holdsExtended
#print axioms satisfies
#print axioms consistent
#print axioms countermodel
end L4Factoidal.OWL.RdfBased.AliasSearch
