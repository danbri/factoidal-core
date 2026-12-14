/-
OWL 2 Mapping to RDF Graphs, second edition, §§3.2.1, 3.2.4.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Application of Tables 11–15. The input supplies the assignments
already made. A rule extends one map at one blank node and consumes
exactly its pattern. An invalid extension cannot be used as a step.
-/
import L4Factoidal.OWL.MappingClassExpressions
import L4Factoidal.OWL.MappingDataExpressions

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

def remove (g matched : GraphDen) : GraphDen := ⟨fun t => t ∈ g ∧ t ∉ matched⟩

namespace Expressions

private def put {α : Type} (old : Subject → Option α) (b : BNodeId) (v : α) :=
  fun x => if x = .bnode b then some v else old x

/-- Ignoring the assignment checks here ensures that an otherwise
matching production cannot be hidden at the stopping condition. -/
inductive Rule (a : Assignments) : GraphDen → Assignments → Prop where
  | inverse {b p f} : InverseRule a b p f →
      Rule a f { a with OPE := put a.OPE b p }
  | data {b d f} : DataRule a b d f →
      Rule a f { a with DR := put a.DR b d }
  | cls {b c f} : ClassRule a b c f →
      Rule a f { a with CE := put a.CE b c }

variable {a a' z : Assignments} {f g r : GraphDen}

theorem Rule.nonempty (h : Rule a f a') : ∃ t, t ∈ f := by
  cases h with
  | inverse p => exact p.nonempty
  | data p => exact p.nonempty
  | cls p => exact p.nonempty

theorem Rule.unchanged (h : Rule a f a') :
    a'.DPE = a.DPE ∧ a'.AP = a.AP ∧
      ∀ i, a'.CE (.iri i) = a.CE (.iri i) ∧ a'.DR (.iri i) = a.DR (.iri i) ∧
        a'.OPE (.iri i) = a.OPE (.iri i) := by
  cases h <;> simp [put]

def Exhausted (a : Assignments) (g : GraphDen) : Prop :=
  ∀ f a', Rule a f a' → ¬ f ⊆ g

theorem exhausted_empty (a : Assignments) : Exhausted a ∅ := by
  intro _ _ rule sub
  obtain ⟨_, h⟩ := rule.nonempty
  exact sub h

/-- The maps remain exclusive and never change an existing value.
An assignment is a function, so a step cannot add two values at a
single argument. There is no fixed depth bound on subexpressions. -/
inductive Run : Assignments → GraphDen → Assignments → GraphDen → Prop where
  | done {a : Assignments} {g : GraphDen} : a.valid → Exhausted a g → Run a g a g
  | step {a a' z : Assignments} {g f r : GraphDen} : a.valid → Rule a f a' → f ⊆ g → a'.extendsMap a →
      Run a' (remove g f) z r → Run a g z r

theorem Run.valid (h : Run a g z r) : z.valid := by
  induction h with
  | done ok _ => exact ok
  | step _ _ _ _ _ ih => exact ih

theorem Run.extendsMap (h : Run a g z r) : z.extendsMap a := by
  induction h with
  | done => exact ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
  | step _ _ _ ext _ ih => exact ih.trans ext

theorem Run.unchanged (h : Run a g z r) : z.DPE = a.DPE ∧ z.AP = a.AP := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | step _ rule _ _ _ ih =>
    exact ⟨ih.1.trans rule.unchanged.1, ih.2.trans rule.unchanged.2.1⟩

theorem Run.exhausted (h : Run a g z r) : Exhausted z r := by
  induction h with
  | done _ ok => exact ok
  | step _ _ _ _ _ ih => exact ih

theorem Run.subset (h : Run a g z r) : r ⊆ g := by
  induction h with
  | done => exact fun _ h => h
  | step _ _ _ _ _ ih => exact fun _ h => (ih h).1

theorem Run.progress (h : Run a g z r) : (z = a ∧ g = r) ∨ ∃ t ∈ g, t ∉ r := by
  cases h with
  | done => exact Or.inl ⟨rfl,rfl⟩
  | step _ rule sub _ run =>
    obtain ⟨t, ht⟩ := rule.nonempty
    exact Or.inr ⟨t, sub ht, fun h => (run.subset h).2 ht⟩

#print axioms Run.valid
#print axioms Run.extendsMap
#print axioms Run.unchanged
#print axioms Run.exhausted
#print axioms Run.progress

end Expressions
end L4Factoidal.OWL.Mapping
