/-
RFC 4646 and RFC 5646 §2.1. The grammar already requires an ASCII
spelling. Reassemble the subtags with their separators to account for
every character of the original lowercased input.
https://www.rfc-editor.org/rfc/rfc4646#section-2.1
https://www.rfc-editor.org/rfc/rfc5646#section-2.1
-/
import L4Factoidal.RDF.Bcp47

namespace L4Factoidal.RDF.Bcp47

private def alphanumeric (w : Subtag) : Prop := ∀ c ∈ w, alnum c

private theorem joined {ws : Words} (h : ∀ w ∈ ws, alphanumeric w) :
    ∀ c ∈ ['-'].intercalate ws, alnum c ∨ c = '-' := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    intro c hc
    by_cases empty : ws = []
    · rw [empty,List.intercalate_singleton] at hc
      exact .inl (h w (.head _) c hc)
    rw [List.intercalate_cons_of_ne_nil empty] at hc
    simp only [List.mem_append,List.mem_singleton] at hc
    rcases hc with (left | sep) | right
    · exact .inl (h w (.head _) c left)
    · exact .inr sep
    · exact ih (fun u hu => h u (.tail _ hu)) c right

private theorem of_parts (s : String) (ne : parts s ≠ [[]])
    (h : ∀ w ∈ parts s, alphanumeric w) : spelling s := by
  refine ⟨fun empty => ne ?_,?_⟩
  · rw [parts,empty]
    rfl
  · have valid := joined h
    rw [parts,List.intercalate_splitOn] at valid
    exact valid

private theorem private_alphanumeric {ws : Words} (h : privateUse ws) :
    ∀ w ∈ ws, alphanumeric w := by
  unfold privateUse at h
  split at h
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | rest
    · intro c hc
      rw [List.mem_singleton.mp hc]
      exact .inl (by unfold alpha; decide)
    · exact (h.2 _ rest).2.2
  · contradiction

private theorem extension_alphanumeric {ws : Words} (h : extension ws) :
    ∀ w ∈ ws, alphanumeric w := by
  unfold extension at h
  split at h
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | rest
    · intro c hc
      rw [List.mem_singleton.mp hc]
      exact h.1
    · exact (h.2.2.2 _ rest).2.2
  · contradiction

private theorem normal_alphanumeric {v : Edition} {ws : Words} (h : normal v ws) :
    ∀ w ∈ ws, alphanumeric w := by
  cases ws with
  | nil => contradiction
  | cons l ws =>
    obtain ⟨t,rfl,lang,hs,ha,hv,he,hp⟩ := h
    intro w hw c hc
    simp only [Tail.words,List.mem_cons,List.mem_append,List.mem_flatten,Option.mem_toList] at hw
    rcases hw with rfl | (((((ext | script) | area) | variant) | extension) | priv)
    · rcases lang with ⟨tok,_⟩ | ⟨tok | tok,_⟩
      all_goals exact .inl (tok.2.2 c hc)
    · rcases lang with ⟨_,hl⟩ | ⟨_,empty⟩
      · exact .inl ((hl.2 _ ext).2.2 c hc)
      · simp [empty] at ext
    · exact .inl ((hs _ script).2.2 c hc)
    · rcases ha _ area with tok | tok
      · exact .inl (tok.2.2 c hc)
      · exact .inr (tok.2.2 c hc)
    · rcases hv _ variant with tok | ⟨tok,_⟩
      all_goals exact tok.2.2 c hc
    · obtain ⟨e,mem,inExt⟩ := extension
      exact extension_alphanumeric (he e mem) w inExt c hc
    · rcases hp with empty | use
      · simp [empty] at priv
      · exact private_alphanumeric use w priv c hc

theorem spelling_of_normal {v : Edition} (s : String) (h : normal v (parts s)) :
    spelling s := by
  refine of_parts s ?_ (normal_alphanumeric h)
  intro empty
  rw [empty] at h
  exact (by decide : ¬ 2 ≤ 0) (primary_length h)

theorem spelling_of_private (s : String) (h : privateUse (parts s)) : spelling s := by
  refine of_parts s ?_ (private_alphanumeric h)
  intro empty
  rw [empty] at h
  exact h

theorem spelling_of_grammar (s : String)
    (h : normal .rfc5646 (parts s) ∨ privateUse (parts s) ∨ s.toLower ∈ grandfathered) :
    spelling s := by
  rcases h with tag | priv | other
  · exact spelling_of_normal s tag
  · exact spelling_of_private s priv
  · have valid : ∀ t ∈ grandfathered, t ≠ "" ∧ ∀ c ∈ t.toList, alnum c ∨ c = '-' := by
      unfold alnum alpha digit
      decide +kernel
    exact valid _ other

/-- The older grandfathered production is a shape. Whether the tag is
registered in a given snapshot is a separate question. -/
theorem spelling_of_grammar4646 (s : String)
    (h : normal .rfc4646 (parts s) ∨ privateUse (parts s) ∨ grandfatheredShape (parts s)) :
    spelling s := by
  rcases h with tag | priv | other
  · exact spelling_of_normal s tag
  · exact spelling_of_private s priv
  · apply of_parts s
    · intro empty
      rw [empty] at other
      exact (by decide : ¬ 1 ≤ 0) other.1.1
    · generalize parts s = ws at other ⊢
      cases ws with
      | nil => contradiction
      | cons l ws =>
        intro w hw c hc
        rcases List.mem_cons.mp hw with rfl | rest
        · exact .inl (other.1.2.2 c hc)
        · exact (other.2.2.2 w rest).2.2 c hc

#print axioms spelling_of_normal
#print axioms spelling_of_private
#print axioms spelling_of_grammar
#print axioms spelling_of_grammar4646
end L4Factoidal.RDF.Bcp47
