import L4Factoidal.OWL.RdfCompatible2004

/-! Controls for reading individual tables in the 2004 Recommendation.
The toy projections below make no claim about the rest of §5.2. -/
namespace L4Factoidal.OWL.Conformance.OWL2004.RdfCompatible.Tests

example : Disallowed (rdf "nil") := disallowed_nil
example : Disallowed (owl "oneOf") := .inr (.inr (by decide))
example : ¬ Disallowed (owl "Thing") := by unfold Disallowed; decide
example : ¬ Disallowed (rdf "subject") := by unfold Disallowed; decide
example : ¬ Disallowed (owl "NamedIndividual") := by unfold Disallowed; decide

variable {R : Type} (i : View R)

-- The second conflict uses no nil classification or excluded URI.
example (rows : EnumerationRows i) : ¬ Separation i (fun _ => False) :=
  empty_conflict i rows _

example (C : R → Prop) : Sequence i C (i.denote (rdf "nil")) [] := .nil

example (l : R) (xs : List R) (p : Sequence i (fun _ => False) l xs) :
    xs = [] ∧ l = i.denote (rdf "nil") := by
  cases p with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ impossible _ _ => contradiction

-- The common rows used here can coexist with §5.3's three equalities.
-- Under this projection every object is a class and a datatype.
private def overlap : View Unit where
  denote _ := ()
  property _ := True
  literalValue _ := True
  extension _ _ _ := True

theorem full_rows : NilRow overlap ∧ EnumerationRows overlap ∧ FullConditions overlap :=
  ⟨trivial,
    ⟨fun _ _ _ => ⟨(),trivial,trivial⟩,fun _ _ _ => ⟨(),trivial,trivial⟩,
     fun _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩,
    ⟨fun _ => trivial,rfl,rfl⟩⟩

-- The checker selection in OWL Test Cases §4.2.2 uses Direct for
-- Lite and DL. The printed §5.4 mode is not a checker selection.
example : Level.dl.theory = .direct := rfl
example : Level.lite.theory = .direct := rfl
example : Level.completeLite.theory = .direct := rfl
example : Level.full.theory = .rdfCompatible := rfl

#print axioms full_rows
end L4Factoidal.OWL.Conformance.OWL2004.RdfCompatible.Tests
