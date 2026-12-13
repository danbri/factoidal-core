/-
SPARQL 1.1 §18.3.1. The variables and blank-node labels in the original
BGP determine the exact two domains of the rewritten pattern.
-/
import L4Factoidal.SPARQL.BgpLowering

namespace L4Factoidal.SPARQL.BgpSpec
open L4Factoidal.Unified

/-- Classification.
Says: every encoded blank-node label is recognized.
Does not say: the label occurs in a query. -/
private theorem hidden (k : String) : isSyntheticBnodeVar (syntheticBnodeVar k) = true :=
  (isSyntheticBnodeVar_iff _).mpr ⟨k, rfl⟩

/-- Disjointness.
Says: an admitted variable never equals an encoded blank-node label.
Does not say: every string is an admitted variable. -/
private theorem explicit_ne {v : String} (ok : isSyntheticBnodeVar v = false) (k : String) :
    syntheticBnodeVar k ≠ v := by
  rintro rfl
  rw [hidden] at ok
  contradiction

/-- Equivalence.
Says: an admitted variable survives the visibility check.
Does not say: the string satisfies the full VARNAME grammar. -/
private theorem visible_explicit {w : String} (ok : isSyntheticBnodeVar w = false) (v : String) :
    (v = w ∧ isSyntheticBnodeVar v = false) ↔ w = v := by
  exact ⟨fun h => h.1.symm, by rintro rfl; exact ⟨rfl, ok⟩⟩

/-- Disjointness.
Says: a generated key cannot pass the visibility check.
Does not say: a blank-node label and a user variable must be spelled differently. -/
private theorem visible_blank (k v : String) :
    ¬ (v = syntheticBnodeVar k ∧ isSyntheticBnodeVar v = false) :=
  fun h => explicit_ne h.2 k h.1.symm

/-- Correspondence.
Says: a rewritten triple keeps exactly the original visible variables.
Does not say: the pattern has a match. -/
private theorem Reads.visible {tp p} (read : Reads tp p) (v : String) :
    (v ∈ tpVars (rewriteBnodeTriple tp) ∧ isSyntheticBnodeVar v = false) ↔
      p.usesVar v := by
  simp only [tpVars, rewriteBnodeTriple, List.mem_append, or_and_right,
    Pattern.usesVar, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · have subj {x s} (h : ReadsS x s) :
        (v ∈ patternSubjectVars (rewriteBnodeSubject x) ∧ isSyntheticBnodeVar v = false) ↔
          s = .var v := by
      cases h <;> simp [rewriteBnodeSubject, patternSubjectVars, visible_blank]
      exact visible_explicit (by assumption) _
    exact subj read.1
  · have pred {x s} (h : ReadsP x s) :
        (v ∈ patternTermVars (rewriteBnodeTerm x) ∧ isSyntheticBnodeVar v = false) ↔
          s = .inr v := by
      cases h <;> simp [rewriteBnodeTerm, patternTermVars]
      exact visible_explicit (by assumption) _
    exact pred read.2.1
  · have obj {x s} (h : ReadsO x s) :
        (v ∈ patternTermVars (rewriteBnodeTerm x) ∧ isSyntheticBnodeVar v = false) ↔
          s = .var v := by
      cases h <;> simp [rewriteBnodeTerm, patternTermVars, visible_blank]
      exact visible_explicit (by assumption) _
    exact obj read.2.2

/-- Correspondence.
Says: the generated keys of one triple encode exactly its blank-node labels.
Does not say: the label belongs to any other pattern. -/
private theorem Reads.hidden {tp p} (read : Reads tp p) (k : String) :
    syntheticBnodeVar k ∈ tpVars (rewriteBnodeTriple tp) ↔ p.usesBlank k := by
  have subj {x s} (h : ReadsS x s) :
      syntheticBnodeVar k ∈ patternSubjectVars (rewriteBnodeSubject x) ↔ s = .blank k := by
    cases h with
    | var v ok => simp [rewriteBnodeSubject, patternSubjectVars, explicit_ne ok]
    | blank b => simp [rewriteBnodeSubject, patternSubjectVars, syntheticBnodeVar_injective, eq_comm]
    | iri => simp [rewriteBnodeSubject, patternSubjectVars]
  have pred {x s} (h : ReadsP x s) :
      syntheticBnodeVar k ∉ patternTermVars (rewriteBnodeTerm x) := by
    cases h with
    | var v ok => simp [rewriteBnodeTerm, patternTermVars, explicit_ne ok]
    | iri => simp [rewriteBnodeTerm, patternTermVars]
  have obj {x s} (h : ReadsO x s) :
      syntheticBnodeVar k ∈ patternTermVars (rewriteBnodeTerm x) ↔ s = .blank k := by
    cases h with
    | var v ok => simp [rewriteBnodeTerm, patternTermVars, explicit_ne ok]
    | blank b => simp [rewriteBnodeTerm, patternTermVars, syntheticBnodeVar_injective, eq_comm]
    | iri | literal => simp [rewriteBnodeTerm, patternTermVars]
  simp only [tpVars, rewriteBnodeTriple, List.mem_append, subj read.1, pred read.2.1,
    or_false, obj read.2.2, Pattern.usesBlank]

/-- Equivalence.
Says: a rewritten key is contributed by some original triple pattern.
Does not say: there is a unique contributing triple pattern. -/
private theorem member_iff (b : Bgp) (v : String) :
    v ∈ bgpVars (b.map rewriteBnodeTriple) ↔
      ∃ tp ∈ b, v ∈ tpVars (rewriteBnodeTriple tp) := by
  simp [bgpVars, List.flatMap_map, List.mem_flatMap]

/-- Correspondence.
Says: the visible keys are exactly the variables of the original BGP.
Does not say: a matching solution exists. -/
theorem visible_iff {b ps} (same : SamePattern b ps) (v : String) :
    (v ∈ bgpVars (b.map rewriteBnodeTriple) ∧ isSyntheticBnodeVar v = false) ↔
      ∃ p ∈ ps, p.usesVar v := by
  rw [member_iff]
  constructor
  · rintro ⟨⟨tp, ht, hv⟩, ok⟩
    obtain ⟨p, hp, read⟩ := same.1 tp ht
    exact ⟨p, hp, (read.visible v).mp ⟨hv, ok⟩⟩
  · rintro ⟨p, hp, hv⟩
    obtain ⟨tp, ht, read⟩ := same.2 p hp
    obtain ⟨mem, ok⟩ := (read.visible v).mpr hv
    exact ⟨⟨tp, ht, mem⟩, ok⟩

/-- Correspondence.
Says: the generated keys are exactly those for blank-node labels of this BGP.
Does not say: blank-node labels share a scope across distinct BGPs. -/
theorem hidden_iff {b ps} (same : SamePattern b ps) (k : String) :
    syntheticBnodeVar k ∈ bgpVars (b.map rewriteBnodeTriple) ↔
      ∃ p ∈ ps, p.usesBlank k := by
  rw [member_iff]
  constructor
  · rintro ⟨tp, ht, hv⟩
    obtain ⟨p, hp, read⟩ := same.1 tp ht
    exact ⟨p, hp, (read.hidden k).mp hv⟩
  · rintro ⟨p, hp, hv⟩
    obtain ⟨tp, ht, read⟩ := same.2 p hp
    exact ⟨tp, ht, (read.hidden k).mpr hv⟩

#print axioms visible_iff
#print axioms hidden_iff

end L4Factoidal.SPARQL.BgpSpec
