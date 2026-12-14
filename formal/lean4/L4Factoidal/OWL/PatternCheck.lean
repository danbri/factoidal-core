/-
A sufficient inconsistency check under OWL 2 Direct Semantics.
A required xsd:string pattern in the finite fragment bounds the
number of distinct fillers. Remove only words that are independently
excluded at the same subject and property. A pattern outside the
reader's fragment supplies no bound.
-/
import L4Factoidal.OWL.PatternReader
import L4Factoidal.OWL.PatternSemantics
import L4Factoidal.OWL.NumericClashes

namespace L4Factoidal.OWL.PatternCheck
open L4Factoidal.RDF Struct DS.Pattern

private def represents (l : WfLiteral) (s : String) : Prop :=
  l = Literal.string s ∨ l = DS.Strings.plain s

private instance (l : WfLiteral) (s : String) : Decidable (represents l s) := by
  unfold represents
  infer_instance

private def pattern (l : WfLiteral) : Option Form :=
  let s := if l.val.datatype = xsdString then l.val.lexicalForm
           else (l.val.lexicalForm.dropSuffix "@").toString
  if represents l s then Reader.read s else none

private def excludes (s : String) : DataRange → Bool
  | .complement (.oneOf ls) => ls.any fun l => decide (represents l s)
  | _ => false

private def possible (rs : List DataRange) (p : Form) : List String :=
  ((Reader.words p).filter fun s => !(rs.any (excludes s))).eraseDups

private def reject (n : Nat) (rs : List DataRange) : Bool :=
  rs.any fun
    | .restriction t fs => t == xsdString && fs.any fun a =>
      a.1 == iri && (pattern a.2).any fun p => decide ((possible rs p).length < n)
    | _ => false

def check (xs : List Axiom) : Bool := NumericClashes.checkWhere reject xs

variable {V Obj Data : Type} {D : DS.DatatypeMap V} (laws : Laws D)
  {v : DS.Vocabulary D} {I : DS.Interpretation v Obj Data}

include laws

private theorem value {l : WfLiteral} {s : String} (hs : DS.Strings.Text s)
    (h : represents l s) : D.value l = some (laws.strings.encode (.text s)) := by
  rcases h with rfl | rfl
  · exact laws.strings.value_string hs
  · exact laws.strings.value_plain hs

private theorem language {l : WfLiteral} {p : Form} (h : pattern l = some p)
    {y : Data} (hit : I.facet xsdString iri l y) :
    ∃ s : String, DS.Strings.Text s ∧ p.language s.toList ∧ I.embed (laws.strings.encode (.text s)) = y := by
  unfold pattern at h
  dsimp only at h
  generalize (if l.val.datatype = xsdString then l.val.lexicalForm else (l.val.lexicalForm.dropSuffix "@").toString) = s at h
  split at h
  · rename_i term
    obtain ⟨legal, word⟩ := Reader.read_iff.mp h
    have eq := congrArg String.ofList word
    rw [String.ofList_toList] at eq
    rw [← eq] at term
    apply (laws.extension I legal _).mp
    rw [DS.Interpretation.facet, laws.literal legal]
    rw [DS.Interpretation.facet, value laws (Form.text legal) term] at hit
    exact hit
  · contradiction

private theorem impossible {n : Nat} {rs : List DataRange} {P : Data → Prop}
    (many : Direct.AtLeast n P) (valid : ∀ y, P y → ∀ r ∈ rs, I.range r y)
    (h : reject n rs = true) : False := by
  obtain ⟨r, hr, hit⟩ := List.any_eq_true.mp h
  split at hit
  · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Option.any_eq_true,
      decide_eq_true_eq] at hit
    obtain ⟨rfl, a, ha, eq, p, hp, short⟩ := hit
    have upper : n ≤ ((possible rs p).map fun s => I.embed (laws.strings.encode (.text s))).length := by
      refine Direct.atLeast_le_length _ ?_ many
      intro y hy
      have inside := valid y hy _ hr
      rw [DS.Interpretation.range] at inside
      have fac := inside.2 a ha
      rw [eq] at fac
      obtain ⟨s, hs, mem, rfl⟩ := language laws hp fac
      refine List.mem_map_of_mem (List.mem_eraseDups.mpr (List.mem_filter.mpr
        ⟨(Reader.words_iff p s).mpr mem, ?_⟩))
      rw [Bool.not_eq_true', List.any_eq_false]
      intro d hd bad
      have constraint := valid _ hy d hd
      unfold excludes at bad
      split at bad
      · rw [DS.Interpretation.range, DS.Interpretation.range] at constraint
        obtain ⟨l, hl, hlit⟩ := List.any_eq_true.mp bad
        exact constraint ⟨l, hl, I.literal_of_value (value laws hs (of_decide_eq_true hlit))⟩
      · contradiction
    rw [List.length_map] at upper
    exact Nat.not_le_of_lt short upper
  · contradiction

omit laws in
theorem sound (v : DS.Vocabulary D) (laws : Laws D)
    {xs : List Axiom} (h : check xs = true) : ¬ DS.Satisfiable v (fun a => a ∈ xs) :=
  NumericClashes.soundWhere v (reject := reject) (impossible laws) h

#print axioms sound

end L4Factoidal.OWL.PatternCheck
