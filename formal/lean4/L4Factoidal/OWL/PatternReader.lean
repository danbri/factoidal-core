/-
Reader for the finite fragment of XSD 1.1 Part 2, Appendix G, specified
in PatternForm. A failure means the input is outside this fragment.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#regexs

The grammar controls which characters are ordinary. The reader finds
the optional pair of delimiters, then checks the grammatical conditions
on the three parts. No escape substitution or search is performed.
-/
import L4Factoidal.OWL.PatternForm

namespace L4Factoidal.OWL.DS.Pattern.Reader

private def outside (c : Char) := c != '('
private def inside (c : Char) := c != ')'

private def extract (xs : List Char) : Option Form :=
  match xs.dropWhile outside with
  | [] => some (.branches xs)
  | '(' :: rest =>
    match rest.dropWhile inside with
    | ')' :: post => some (.group (xs.takeWhile outside) (rest.takeWhile inside) post)
    | _ => none
  | _ => none

def read (s : String) : Option Form :=
  (extract s.toList).filter fun p => decide p.legal

private theorem render_extract {xs : List Char} {p : Form} (h : extract xs = some p) :
    p.render = xs := by
  unfold extract at h
  split at h
  · cases h; rfl
  next rest left =>
    split at h
    next post right =>
      cases h
      have outer := List.takeWhile_append_dropWhile (p := outside) (l := xs)
      have inner := List.takeWhile_append_dropWhile (p := inside) (l := rest)
      rw [left] at outer
      rw [right] at inner
      rw [Form.render, inner, outer]
    next => contradiction
  next => contradiction

private theorem extract_render {p : Form} (h : p.legal) : extract p.render = some p := by
  cases p with
  | branches body =>
    have ok : ∀ c ∈ body, outside c = true := by
      intro c hc
      apply bne_iff_ne.mpr
      rcases h c hc with normal | rfl
      · exact normal_ne_left normal
      · decide
    have done : body.dropWhile outside = [] := by
      simpa using List.dropWhile_append_of_pos (l₂ := []) ok
    simp [extract, Form.render, done]
  | group pre body post =>
    have front : ∀ c ∈ pre, outside c = true :=
      fun c hc => bne_iff_ne.mpr (normal_ne_left (h.1 c hc))
    have middle : ∀ c ∈ body, inside c = true := by
      intro c hc
      apply bne_iff_ne.mpr
      rcases h.2.1 c hc with normal | rfl
      · exact normal_ne_right normal
      · decide
    simp only [extract, Form.render, List.dropWhile_append_of_pos front,
      List.takeWhile_append_of_pos front, List.dropWhile_append_of_pos middle,
      List.takeWhile_append_of_pos middle, List.takeWhile_cons_of_neg (by decide : ¬ outside '('),
      List.dropWhile_cons_of_neg (by decide : ¬ outside '('),
      List.takeWhile_cons_of_neg (by decide : ¬ inside ')'),
      List.dropWhile_cons_of_neg (by decide : ¬ inside ')'), List.append_nil]

theorem read_iff {s : String} {p : Form} :
    read s = some p ↔ p.legal ∧ p.render = s.toList := by
  rw [read, Option.filter_eq_some_iff, decide_eq_true_eq]
  refine ⟨fun h => ⟨h.2, render_extract h.1⟩, fun h => ⟨?_, h.1⟩⟩
  rw [← h.2]
  exact extract_render h.1

/-- Enumerate alternatives, retaining empty and repeated branches.
Only membership in this enumeration is used for language recognition. -/
def words : Form → List String
  | .branches body => (body.splitOn '|').map String.ofList
  | .group pre body post => (body.splitOn '|').map fun x => String.ofList (pre ++ x ++ post)

private theorem ofList_eq (xs : List Char) (s : String) :
    String.ofList xs = s ↔ s.toList = xs := by
  rw [← String.toList_inj, String.toList_ofList, eq_comm]

theorem words_iff (p : Form) (s : String) : s ∈ words p ↔ p.language s.toList := by
  cases p with
  | branches => simp [words, Form.branches_iff, ofList_eq]
  | group => simp only [words, Form.group_iff, List.mem_map, ofList_eq]

#print axioms read_iff
#print axioms words_iff

end L4Factoidal.OWL.DS.Pattern.Reader
