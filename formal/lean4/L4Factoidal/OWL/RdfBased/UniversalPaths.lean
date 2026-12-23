/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.10, 5.11 and 5.14.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A nonempty sequence of universal properties connects all pairs.
For a key, every pair already shares a value at every position.
These consequences hold for any RDF interpretation.
-/
import L4Factoidal.OWL.RdfBased.RepeatedClasses
import L4Factoidal.OWL.RdfBased.PropertyTables

namespace L4Factoidal.OWL.RdfBased.PropertyList
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {ps : List i.idom}

private theorem loop (full : ∀ q ∈ ps, ∀ x y, i.iext q x y) (a : i.idom) :
    PropertyPath i ps a a := by
  induction ps with
  | nil => exact rfl
  | cons q qs ih =>
    exact ⟨a,full q (by simp) a a,ih (fun r h => full r (by simp [h]))⟩

/-- Table 5.11, semantic consequence.
Says: any nonempty list of universal relations connects every pair.
Does not say: a chain containing no properties connects every pair. -/
theorem path (full : ∀ q ∈ ps, ∀ x y, i.iext q x y)
    (ne : ps ≠ []) (x y : i.idom) : PropertyPath i ps x y := by
  cases ps with
  | nil => exact (ne rfl).elim
  | cons q qs =>
    exact ⟨y,full q (by simp) x y,loop (i := i) (ps := qs) (fun r h => full r (by simp [h])) y⟩

/-- Table 5.14, semantic equivalence.
Says: universal key properties test whether a class has at most one member.
Does not say: a shared key value implies that either resource is a member. -/
theorem key_iff (full : ∀ q ∈ ps, ∀ x y, i.iext q x y) (c : i.idom) :
    KeyCondition i c ps ↔ ∀ x y, icext i x c → icext i y c → x = y := by
  rw [keyCondition_iff]
  constructor
  · intro h x y hx hy
    exact h x y hx hy (fun q hq => ⟨x,full q hq x x,full q hq y x⟩)
  · exact fun h x y hx hy _ => h x y hx hy

/-- Table 5.10, semantic equivalence.
Says: repeating an inhabited property at distinct positions violates disjointness.
Does not say: a repeated property with empty extension violates disjointness. -/
theorem disjoint_iff {p : i.idom} (rep : Repeats p ps)
    (typed : icext i p (i.iIri RDFS.rdfProperty)) (hit : ∃ x y, i.iext p x y) :
    RelationTables.DisjointProperties i ps ↔ ps = [p] := by
  constructor
  · intro dj
    cases ps with
    | nil => exact (List.not_mem_nil rep.member).elim
    | cons a as =>
      have eq := (rep a).mp (by simp)
      cases as with
      | nil => rw [eq]
      | cons b bs =>
        have eq' := (rep b).mp (by simp)
        subst a b
        obtain ⟨x,y,h⟩ := hit
        exact (dj.2 ⟨0,by simp⟩ ⟨1,by simp⟩
          (fun e => Nat.zero_ne_one (congrArg Fin.val e)) x y h h).elim
  · rintro rfl
    refine ⟨rep.all.mpr typed,?_⟩
    intro j k ne
    exact (ne ((by decide +kernel : ∀ a b : Fin 1, a = b) j k)).elim

#print axioms path
#print axioms key_iff
#print axioms disjoint_iff
end L4Factoidal.OWL.RdfBased.PropertyList
