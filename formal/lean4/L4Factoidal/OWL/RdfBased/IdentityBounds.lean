/-
OWL 2 RDF-Based Semantics (2012), Tables 5.6 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Every resource has exactly one successor under I(owl:sameAs).
A class qualifier retains or excludes that very resource. These laws
concern restrictions already present in an interpretation and make
no assumption about names, comprehension or the size of IR.
-/
import L4Factoidal.OWL.RdfBased.MaximumLaws

namespace L4Factoidal.OWL.RdfBased.IdentityBounds
open L4Factoidal.RDF RL RestrictionTables

/-- A singleton satisfies the lower, upper and exact bounds at one. -/
theorem one {A : Type} {P : A → Prop} {x : A} (id : ∀ y, P y ↔ x = y) (k : Bound) :
    k.holds 1 P := by
  have lo := (minimum_one P).mpr ⟨x,(id x).mpr rfl⟩
  have hi := (MaximumLaws.one_iff P).mpr fun a b ha hb =>
    ((id a).mp ha).symm.trans ((id b).mp hb)
  cases k with
  | minimum => exact lo
  | maximum => exact hi
  | exactly => exact ⟨lo,hi⟩

/-- Compare the requested bound n with a known finite count m. -/
def AtCount (k : Bound) (n m : Nat) : Prop :=
  match k with
  | .minimum => n ≤ m
  | .maximum => m ≤ n
  | .exactly => m = n

/-- Table 5.6 counts distinct values. Restricting an injection to
fewer indices proves both directions of the numerical comparison. -/
theorem at_count {A : Type} {P : A → Prop} {m : Nat} (count : Bound.exactly.holds m P)
    (k : Bound) (n : Nat) : k.holds n P ↔ AtCount k n m := by
  have lower (a : Nat) : Direct.AtLeast a P ↔ a ≤ m :=
    ⟨fun many => Nat.le_of_not_lt fun lt => count.2 (many.weaken lt (fun _ h => h)),
     fun le => count.1.weaken le (fun _ h => h)⟩
  cases k <;> simp only [Bound.holds,lower,AtCount] <;> omega

variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {z c : i.idom} {n : Nat}
include h

/-- Without a qualifier every individual has count one. -/
theorem unqualified (k : Bound)
    (bound : i.iext (i.iIri k.predicate) z (p.numbers.value n))
    (link : i.iext (i.iIri owlOnProperty) z (i.iIri owlSameAs)) (x : i.idom) :
    icext i x z ↔ AtCount k n 1 :=
  (h.restrictions.cardinality k z n _ bound link x).trans
    (at_count (one (h.relations.sameAs x) .exactly) k n)

/-- With owl:onClass the count is one inside the class and zero
outside it. No enumeration of the class extension is required. -/
theorem qualified (k : Bound)
    (bound : i.iext (i.iIri k.qualified) z (p.numbers.value n))
    (qualifier : i.iext (i.iIri owlOnClass) z c)
    (link : i.iext (i.iIri owlOnProperty) z (i.iIri owlSameAs)) (x : i.idom) :
    icext i x z ↔ (icext i x c ∧ AtCount k n 1) ∨ (¬ icext i x c ∧ AtCount k n 0) := by
  rw [h.restrictions.onClass k z n _ _ bound link qualifier x]
  by_cases mem : icext i x c
  · simp only [mem,true_and,not_true_eq_false,false_and,or_false]
    apply at_count
    apply one (x := x)
    intro y
    rw [h.relations.sameAs x y]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,mem⟩⟩
  · simp only [mem,false_and,not_false_eq_true,true_and,false_or]
    apply at_count
    apply (exactly_zero _).mpr
    rintro ⟨y,edge,inside⟩
    exact mem ((h.relations.sameAs x y).mp edge ▸ inside)

#print axioms one
#print axioms at_count
#print axioms unqualified
#print axioms qualified
end L4Factoidal.OWL.RdfBased.IdentityBounds
