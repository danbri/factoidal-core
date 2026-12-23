/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Search for a countermodel of a single graph implication. The premise
uses one checked assignment to disjoint classes. A complement edge
in the conclusion must have a named endpoint that receives one of
these classes. Conclusion blanks always have a fresh scope.
-/
import L4Factoidal.OWL.RdfBased.DisjointModelCheck

namespace L4Factoidal.OWL.RdfBased.DisjointComplementCheck
open L4Factoidal.RDF RL
open SharedRestrictionCheck (resourceOnly)

variable {xs xs' ys ys' : List Triple}

/-- This is the name assignment used by AliasReduction.witness.
All named positions, including vocabulary names, use Rename.target. -/
def change (xs : List Triple) : Rename.Change :=
  ⟨(DisjointModelCheck.plan xs).names,true⟩

def anchor (f : Rename.Change) (u : WfIri) : Bool :=
  decide (Rename.target f u = owlReflexiveProperty ∨ Rename.target f u = owlIrreflexiveProperty)

def blocked (f : Rename.Change) (t : Triple) : Bool :=
  decide (t.p = owlComplementOf) &&
    ((match t.s with | .iri u => anchor f u | .bnode _ => false) ||
     (match t.o with | .iri u => anchor f u | _ => false))

/-- Both inputs are finite presentations of resource graphs. The checker
has no information about separate imported graphs or §7 rewritings. -/
def check (xs ys : List Triple) : Bool :=
  DisjointModelCheck.check xs && resourceOnly xs && resourceOnly ys &&
    ys.all AliasInput.names && ys.any (blocked (change xs))

theorem check_congr (left : ∀ t, t ∈ xs ↔ t ∈ xs') (right : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,DisjointModelCheck.check_congr left,change,DisjointModelCheck.plan_congr left,
    resourceOnly,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,left,right]

variable (ok : check xs ys = true)
include ok

theorem verified : DisjointModelCheck.check xs = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1.1

theorem source : resourceOnly xs = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1.2

theorem target : resourceOnly ys = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.2

theorem names : xs.all AliasInput.names = true ∧ ys.all AliasInput.names = true := by
  have h := verified ok
  simp only [DisjointModelCheck.check,check,Bool.and_eq_true] at h ok
  exact ⟨h.1.1.2,ok.1.2⟩

theorem obstruction : ∃ t ∈ ys, blocked (change xs) t = true :=
  List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2

#print axioms check_congr
#print axioms verified
#print axioms source
#print axioms target
#print axioms names
#print axioms obstruction
end L4Factoidal.OWL.RdfBased.DisjointComplementCheck
