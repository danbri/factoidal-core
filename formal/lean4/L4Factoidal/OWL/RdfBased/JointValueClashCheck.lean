/-
Executable OWL 2 value comparisons for RDF 2004 typed literals.
A missing reading can reflect the floating reader's exponent limit.
A refused comparison supplies no evidence, in either direction.
-/
import L4Factoidal.OWL.RdfBased.JointValueClash
import L4Factoidal.OWL.NumericCode
import L4Factoidal.OWL.FloatingReader

namespace L4Factoidal.OWL.RdfBased.JointValueClash
open L4Factoidal.RDF Spec2004 DS JointDatatypes VocabularyTables
open Struct.DL.DatatypeVocabulary (RealFamily)

def read (a : Typed) : Option Value :=
  if RealFamily a.datatype.val then
    (Numeric.readLexical a.datatype a.text).map Value.rational
  else if a.datatype = xsdString then
    if Strings.Text a.text then some (.text a.text) else none
  else
    (Floating.format a.datatype).bind fun f =>
      (Floating.Reader.parse a.text).map fun i => .floating f (Floating.reference.interpret f i)

/-- Reader soundness.
Says: each accepted reading follows the partial lexical mapping.
Does not say: every lexical form is accepted. -/
theorem read_sound {a : Typed} {v : Value} (h : read a = some v) : Denotes a v := by
  unfold read at h
  split at h
  · obtain ⟨_,hq,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Numeric.readLexical_eq] at hq
    exact .rational hq
  split at h
  · rename_i ht
    split at h
    · cases h
      exact .text ht ‹_›
    contradiction
  obtain ⟨f,hf,hv⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp hv
  refine .floating (Floating.format_eq_some.mp hf) ?_
  rw [Floating.Rule.lexical,Floating.Reader.sound hi]
  rfl

/-- Require two values before comparing their identities. -/
def Different (a b : Typed) : Prop :=
  (read a).isSome ∧ (read b).isSome ∧ read a ≠ read b

instance (a b : Typed) : Decidable (Different a b) := by
  unfold Different
  infer_instance

private def excluded (u : WfIri) : Value → Bool
  | .rational q => decide (Numeric.integerType u ∧
      ¬ (q = (q.num : Rat) ∧ Numeric.inBounds u q.num))
  | .text _ | .floating .. => decide (RealFamily u.val)

/-- Integer bounds and separation from the real family. -/
def Outside (a : Typed) (u : WfIri) : Prop := (read a).any (excluded u) = true

instance (a : Typed) (u : WfIri) : Decidable (Outside a u) := by
  unfold Outside
  infer_instance

variable (o : Options) {a b : Typed} {u : WfIri}

/-- Comparison soundness.
Says: both datatype names occur in the map and the two lexical
forms have distinct values.
Does not say: two distinct lexical forms always have distinct values. -/
theorem different (h : Different a b) :
    a.datatype ∈ datatypeNames ∧ b.datatype ∈ datatypeNames ∧
    ∃ x y, (direct o).lexical a.datatype a.text = some x ∧
      (direct o).lexical b.datatype b.text = some y ∧ x ≠ y := by
  obtain ⟨ha,hb,ne⟩ := h
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hb
  have lx := lexical o (read_sound hx)
  have ly := lexical o (read_sound hy)
  refine ⟨(standard o _).mp ((direct o).space_name ((direct o).lexical_mem lx)),
    (standard o _).mp ((direct o).space_name ((direct o).lexical_mem ly)),
    _,_,lx,ly,fun eq => ne ?_⟩
  rw [hx,hy,(image_eq o).mp eq]

/-- Exclusion soundness.
Says: the mapped value falls outside the specified datatype range.
Does not say: the lexical form is ill-typed in its own datatype. -/
theorem outside (h : Outside a u) :
    a.datatype ∈ datatypeNames ∧ u ∈ datatypeNames ∧
    ∃ x, (direct o).lexical a.datatype a.text = some x ∧ ¬ (direct o).space u x := by
  unfold Outside at h
  cases hx : read a with
  | none => simp [hx] at h
  | some v =>
    have lx := lexical o (read_sound hx)
    have ok : excluded u v = true := by simpa only [hx,Option.any_some] using h
    refine ⟨(standard o _).mp ((direct o).space_name ((direct o).lexical_mem lx)),
      JointRange.real_named o ?_,_,lx,?_⟩
    · cases v <;> simp only [excluded,decide_eq_true_eq] at ok
      · exact JointRange.integer_real ok.1
      all_goals exact ok
    · cases v <;> simp only [excluded,decide_eq_true_eq] at ok
      · exact fun mem => ok.2 ((integer_iff o ok.1).mp mem)
      all_goals exact outside_real o ok (by intro q; nofun)

#print axioms read_sound
#print axioms different
#print axioms outside
end L4Factoidal.OWL.RdfBased.JointValueClash
