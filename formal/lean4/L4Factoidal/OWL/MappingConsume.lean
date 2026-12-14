/-
Finite consumption of an exact graph of matched triples. The model
uses GraphDen, the reader uses a list as a presentation only.
-/
import L4Factoidal.OWL.MappingMatch

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF

structure Remainder (xs : List Triple) (required : GraphDen) where
  rest : List Triple
  present : required ⊆ GraphDen.ofList xs
  residual : remove (.ofList xs) required = .ofList rest
  smaller : rest.length < xs.length

/-- The whole match is required. All copies of each matched triple
are removed. A match consumes at least one distinct triple. -/
def take (xs ts : List Triple) : Option (Remainder xs (.ofList ts)) :=
  if ok : ts.all xs.contains = true then
    match ts with
    | [] => none
    | t :: tail =>
      let rest := xs.filter fun u => !(t :: tail).contains u
      have found : GraphDen.ofList (t :: tail) ⊆ .ofList xs := by
        intro u hu
        exact List.contains_iff_mem.mp (List.all_eq_true.mp ok u hu)
      have removed : remove (.ofList xs) (.ofList (t :: tail)) = .ofList rest := by
        apply GraphDen.ext
        intro u
        change (u ∈ xs ∧ u ∉ t :: tail) ↔ u ∈ rest
        simp only [rest, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      have sub : rest.Sublist xs := List.filter_sublist
      have smaller : rest.length < xs.length := by
        apply Nat.lt_of_le_of_ne sub.length_le
        intro eq
        have mem : t ∈ rest := sub.eq_of_length eq ▸
          (show t ∈ xs from found (List.mem_cons_self ..))
        simp [rest] at mem
      some ⟨rest,found,removed,smaller⟩
  else none

end L4Factoidal.OWL.Mapping.Match
