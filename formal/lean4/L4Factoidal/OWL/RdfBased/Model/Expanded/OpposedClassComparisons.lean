/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4, 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The witness changes one type assertion at a property. Every old type
profile still occurs. In the other direction, each pair of membership
tests in the new interpretation has the same outcome at some resource
in the old one. This suffices for binary class comparisons.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedClasses

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
variable {M : Family}

/-- Model equation.
Says: the two old properties have identical types at all resources.
Does not say: the properties themselves have identical extensions. -/
private theorem copy (c : U M) : typ (.base 15) c ↔ typ (.base 63) c := by
  have fixed : ∀ i : Point, Rel (lo 0) 15 i ↔ Rel (lo 0) 63 i := by
    unfold Rel
    decide +kernel
  cases c with
  | dt _ => simp [typ]
  | _ => exact fixed _

/-- Preservation.
Says: every type profile in the original domain still occurs.
Does not say: the resource realising it is unique. -/
theorem originalProfile (x : U M) : ∃ y, ∀ c, typ x c ↔ classify y c := by
  by_cases h : tag x = 15
  · have eq : x = .base 15 := pin h (by rw [h]; decide)
    subst x
    exact ⟨.base 63, fun c => (copy c).trans (preserved (by rw [tag_base]; decide)).symm⟩
  · exact ⟨x, fun _ => (preserved h).symm⟩

/-- Simulation.
Says: each new pair of type tests occurred in the original model.
Does not say: every larger tuple of tests occurred in that model. -/
theorem pairProfile (x c d : U M) :
    ∃ y, (typ y c ↔ classify x c) ∧ (typ y d ↔ classify x d) := by
  by_cases h : tag x = 15
  · have eq : x = .base 15 := pin h (by rw [h]; decide)
    subst x
    have other (b : U M) :
        ∃ y, (typ y b ↔ classify (.base 15) b) ∧ ¬ typ y (cls 10) := by
      let p : Point := if tag b = 34 then 55 else 1
      refine ⟨.base p, ?_, ?_⟩
      · have test : ∀ j : Point, Rel (lo 0) (if j = 34 then 55 else 1) j ↔
            Rel (lo 0) 15 j ∧ ¬ (15 = (15 : Point) ∧ j = 35) := by
          unfold Rel
          decide +kernel
        cases b with
        | dt _ => simp [typ,classify]
        | _ => exact test _
      · dsimp only [p]
        split <;> rw [type_cls] <;> unfold member Mem <;> rw [tag_base] <;> decide +kernel
    have at35 (b : U M) (e : tag b = 35) : b = cls 10 := pin e (by rw [e]; decide)
    by_cases hc : tag c = 35
    · obtain ⟨y,yd,ny⟩ := other d
      exact ⟨y,iff_of_false (at35 c hc ▸ ny) (fun t => t.2 ⟨rfl,hc⟩),yd⟩
    by_cases hd : tag d = 35
    · obtain ⟨y,yc,ny⟩ := other c
      exact ⟨y,yc,iff_of_false (at35 d hd ▸ ny) (fun t => t.2 ⟨rfl,hd⟩)⟩
    exact ⟨.base 15,(unchanged hc).symm,(unchanged hd).symm⟩
  · exact ⟨x,(preserved h).symm,(preserved h).symm⟩

/-- Invariance.
Says: universal conditions on two class memberships are preserved both ways.
Does not say: every OWL condition is of this form. -/
theorem binaryTests (c d : U M) (P : Prop → Prop → Prop) :
    (∀ x, P (typ x c) (typ x d)) ↔ (∀ x, P (classify x c) (classify x d)) := by
  constructor
  · intro h x
    obtain ⟨y,yc,yd⟩ := pairProfile x c d
    rw [← yc,← yd]
    exact h y
  · intro h x
    obtain ⟨y,agree⟩ := originalProfile x
    rw [agree c,agree d]
    exact h y

/-- Model equation.
Says: membership in the class of classes is unchanged.
Does not say: every extension is unchanged. -/
theorem isClass (x : U M) : classify x (cls 0) ↔ member 0 x :=
  (unchanged (by rw [tag_cls]; decide)).trans (type_cls 0 x)

/-- Invariance.
Says: the subclass relation uses the existing pairs.
Does not say: these are all OWL subclasses in other models. -/
theorem subC_iff (c d : U M) :
    subC c d ↔ classify c (cls 0) ∧ classify d (cls 0) ∧ ∀ x, classify x c → classify x d :=
  and_congr (isClass _).symm (and_congr (isClass _).symm (binaryTests c d (fun p q => p → q)))

/-- Invariance.
Says: extension equality of classes uses the existing pairs.
Does not say: classes of equal extension must be identical. -/
theorem eqC_iff (c d : U M) :
    eqC c d ↔ classify c (cls 0) ∧ classify d (cls 0) ∧ ∀ x, classify x c ↔ classify x d :=
  and_congr (isClass _).symm (and_congr (isClass _).symm (binaryTests c d Iff))

/-- Invariance.
Says: disjointness of classes uses the existing pairs.
Does not say: representatives of disjoint classes must differ. -/
theorem disC_iff (c d : U M) :
    disC c d ↔ classify c (cls 0) ∧ classify d (cls 0) ∧ ∀ x, classify x c → classify x d → False :=
  and_congr (isClass _).symm (and_congr (isClass _).symm (binaryTests c d (fun p q => p → q → False)))

/-- Invariance.
Says: complementarity of classes uses the existing pairs.
Does not say: every class has a complement in the model. -/
theorem complement (c d : U M) :
    complC c d ↔ classify c (cls 0) ∧ classify d (cls 0) ∧ ∀ x, classify x c ↔ ¬ classify x d :=
  and_congr (isClass _).symm (and_congr (isClass _).symm (binaryTests c d (fun p q => p ↔ ¬ q)))

#print axioms isClass
#print axioms subC_iff
#print axioms eqC_iff
#print axioms disC_iff
#print axioms complement
#print axioms originalProfile
#print axioms pairProfile
#print axioms binaryTests
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
