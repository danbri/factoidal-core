/-
OWL 2 RDF-Based Semantics (2012), Tables 5.5, 5.6, 5.8, 5.9 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A nonempty finite class cannot dominate a disjoint union of two
classes that each dominate it. The lower bounds apply even when the
ambient domain is infinite and the enumeration repeats values.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.DirectDisjointBounds
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.RdfBased.FiniteGrowth
open L4Factoidal.RDF RL

/-- Every finite lower bound for the first extension holds for the second. -/
def Le (i : RDF.Interp) (a b : i.idom) : Prop :=
  ∀ n, Direct.AtLeast n (fun x => icext i x a) → Direct.AtLeast n (fun x => icext i x b)

variable {i : RDF.Interp} {p : Parameters i} {a b c d q s t : i.idom}

theorem subset (inc : ∀ x, icext i x a → icext i x b) : Le i a b :=
  fun n h => h.weaken (Nat.le_refl n) inc

theorem trans (ab : Le i a b) (bc : Le i b c) : Le i a c :=
  fun n h => bc n (ab n h)

variable (h : SemanticTables i p)
include h

/-- An existential requirement supplies a target for each source.
Inverse functionality keeps those targets distinct. Functionality
and names for witnesses are unnecessary. -/
theorem someValues (prop : i.iext (i.iIri owlOnProperty) a q)
    (fill : i.iext (i.iIri owlSomeValuesFrom) a b)
    (inv : icext i q (i.iIri owlInverseFunctionalProperty)) : Le i a b := by
  rintro n ⟨f,inj,member⟩
  have witness (j : Fin n) := (h.restrictions.someValues a b q fill prop _).mp (member j)
  let g := fun j => Classical.choose (witness j)
  have pair (j : Fin n) : i.iext q (f j) (g j) ∧ icext i (g j) b :=
    Classical.choose_spec (witness j)
  refine ⟨g,?_,fun j => (pair j).2⟩
  intro j k eq
  apply inj
  exact ((h.properties.inverseFunctional _).mp inv).2 _ _ _ (pair j).1
    (by rw [eq]; exact (pair k).1)

/-- Repeatedly grow a finite family by one. No distinctness of
entries in the enumeration is required, nor any names for B or C. -/
theorem conflict {xs : List i.idom} (nonempty : xs ≠ [])
    (enum : i.iext (i.iIri owlOneOf) a s) (items : SeqIs i s xs)
    (union : i.iext (i.iIri owlUnionOf) d t) (parts : SeqIs i t [b,c])
    (apart : i.iext (i.iIri owlDisjointWith) b c)
    (ab : Le i a b) (ac : Le i a c) (da : Le i d a) : False := by
  have members := ((h.boolean.oneOf _ _ _ items).mp enum).2
  have join := ((h.boolean.unionOf _ _ _ parts).mp union).2.2
  have start : Direct.AtLeast 1 (fun x => icext i x a) := by
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    exact ⟨fun _ => x,fun j k _ => Fin.ext (by omega),
      fun _ => (members _).mpr List.mem_cons_self⟩
  have growth (n : Nat) : Direct.AtLeast (n+1) (fun x => icext i x a) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have more := (ab _ ih).add_of_disjoint (ac 1 start)
        ((h.relations.disjointWith _ _).mp apart).2.2
      apply da
      apply more.weaken (Nat.le_refl _)
      rintro y (left | right)
      · exact (join y).mpr ⟨b,by simp,left⟩
      · exact (join y).mpr ⟨c,by simp,right⟩
  exact Nat.not_succ_le_self xs.length
    (Direct.atLeast_le_length xs (fun y => (members y).mp) (growth xs.length))

#print axioms subset
#print axioms trans
#print axioms someValues
#print axioms conflict
end L4Factoidal.OWL.RdfBased.FiniteGrowth
