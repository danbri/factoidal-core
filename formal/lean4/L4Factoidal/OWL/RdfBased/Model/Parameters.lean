/-
The three infinite sets of values and the optional tuple operation
used in the example. Table 5.6 imposes no additional requirements on
a restriction when there is no owl:onProperty or owl:onProperties
edge. The nonnegative integers still require an injection into IR.
-/
import L4Factoidal.OWL.RdfBased.Model.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF RL RestrictionTables

private theorem value_at (x : Node) (c : Kind) (index : Point)
    (test : ∀ i : Point, Mem (ext c) (Block i) ↔ Block i = index) :
    member c x ↔ Block (point x) = index :=
  (ext_block c (point x)).symm.trans (test _)

theorem number_iff (x : Node) : member 16 x ↔ ∃ n, x = .number n := by
  rw [value_at x 16 46 (by unfold Mem; decide +kernel)]
  cases x <;> simp [Fin.ext_iff] <;> omega

theorem xml_iff (x : Node) : member 17 x ↔ ∃ n, x = .xml n := by
  rw [value_at x 17 49 (by unfold Mem; decide +kernel)]
  cases x <;> simp [Fin.ext_iff] <;> omega

theorem string_iff (x : Node) : member 18 x ↔ ∃ n, x = .string n := by
  rw [value_at x 18 52 (by unfold Mem; decide +kernel)]
  cases x <;> simp [Fin.ext_iff] <;> omega

theorem real_iff (x : Node) : member 19 x ↔ ∃ n, x = .number n := number_iff x

def numbers : NonnegativeValues model where
  value := Node.number
  distinct := Node.number.inj
  extension x := (classOf 16 x).trans ((number_iff x).trans
    (exists_congr fun _ => eq_comm))

def tuples : TupleExtension model where
  member c _ ys := ∀ j, icext model (ys j) c
  unary c ys := by
    refine ⟨fun h => h 0,fun h j => ?_⟩
    have eq : j = 0 := Fin.ext (by omega)
    exact eq ▸ h

def parameters (multiple : Bool) : Parameters model where
  numbers := numbers
  tuples := if multiple then some tuples else none
  facets := {
    space := fun _ _ _ => False
    values := fun _ _ _ _ => False
    subset := fun _ _ _ _ h => h.elim
    coherent := fun _ _ _ _ h => h.elim }

theorem mode (multiple : Bool) : (parameters multiple).tuples.isSome = multiple := by
  cases multiple <;> rfl

set_option maxHeartbeats 1000000

theorem restrictions : RestrictionTables model numbers where
  someValues _ _ _ _ e := (no_link _ _ e).elim
  allValues _ _ _ _ e := (no_link _ _ e).elim
  hasValue _ _ _ _ e := (no_link _ _ e).elim
  hasSelf _ _ _ _ e := (no_link _ _ e).elim
  cardinality _ _ _ _ _ e := (no_link _ _ e).elim
  onClass _ _ _ _ _ _ e := (no_link _ _ e).elim
  onData _ _ _ _ _ _ e := (no_link _ _ e).elim

theorem tuple_conditions (t : TupleExtension model) : OnProperties model t where
  someValues _ _ _ _ seq ne := (ne (only_nil seq).2).elim
  allValues _ _ _ _ seq ne := (ne (only_nil seq).2).elim

theorem facet_table (F : Facets model) : FacetTable model F :=
  fun _ _ _ _ _ e => (no_link _ _ e).elim

#print axioms numbers
#print axioms restrictions
#print axioms tuple_conditions
#print axioms facet_table
end L4Factoidal.OWL.RdfBased.Model
