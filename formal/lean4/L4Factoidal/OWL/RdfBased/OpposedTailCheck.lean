/-
A sufficient test for a missing list in the interpretation proposed
by OpposedCheck. The subject of the first edge and the tail cell are
chosen from the conclusion alone. There is no comparison of blank
node identifiers across graph boundaries.
-/
import L4Factoidal.OWL.RdfBased.OpposedCheck

namespace L4Factoidal.OWL.RdfBased.OpposedTailCheck
open L4Factoidal.RDF RL SharedRestrictionCheck

def entry (p : AliasSearch.Plan) (t : Triple) : Bool :=
  match t.o with
  | .iri u => t.p == rdfFirst && Rename.target p.change u == owlNothing
  | _ => false

def impossible (p : AliasSearch.Plan) (ys : List Triple) (t : Triple) : Bool :=
  entry p t && ys.any fun v =>
    entry p v && decide ((⟨t.s,rdfRest,v.s.toTerm⟩ : Triple) ∈ ys)

def check (xs ys : List Triple) : Bool :=
  OpposedCheck.check xs && resourceOnly ys && AliasProjection.compatible ys &&
    ys.any (impossible (OpposedCheck.plan xs) ys)

variable {xs ys xs' ys' : List Triple}

/-- Invariance.
Says: checking a missing tail depends on the two sets of triples.
Does not say: the conclusion's blank nodes have fixed denotations. -/
theorem check_congr (src : ∀ t, t ∈ xs ↔ t ∈ xs') (dst : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  have eq (p : AliasSearch.Plan) : impossible p ys = impossible p ys' := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [impossible,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,dst]
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.any_eq_true,OpposedCheck.check_congr src,
    OpposedCheck.plan_congr src,AliasProjection.compatible_congr dst,Legacy.resource_congr dst,eq,dst]

/-- Sufficient test of non-entailment on finite sets of triples. -/
def checkGraphs : FiniteGraph → FiniteGraph → Bool :=
  FiniteGraph.lift₂ check (fun left right =>
    check_congr (GraphDen.ofList_eq_iff.mp left) (GraphDen.ofList_eq_iff.mp right))

#print axioms check_congr
end L4Factoidal.OWL.RdfBased.OpposedTailCheck
