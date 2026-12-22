/-
BCP 47, RFC 4646 and RFC 5646 §2.1. Recognise the sequence of
extensions and optional private-use part after the variants in
langtag. The subtags are already lowercased. Identifier uniqueness
and registration are separate from this grammar check.
-/
import L4Factoidal.RDF.Bcp47Decide

namespace L4Factoidal.RDF.Bcp47.Check

/-- After x every remaining subtag belongs to private use, including
any further singletons. At least one subtag is required. -/
def privateTag : Words → Bool
  | ['x'] :: rest => decide (rest ≠ []) && rest.all fun w => decide (token alnum 1 8 w)
  | _ => false

theorem privateTag_iff (ws : Words) : privateTag ws = true ↔ privateUse ws := by
  unfold privateTag privateUse
  split <;> simp [List.all_eq_true]

private def body (w : Subtag) : Bool := decide (token alnum 2 8 w)

/-- An extension must contain a singleton followed by at least one
body subtag. A maximal run of further 2–8 character subtags cannot
consume a singleton beginning the next extension or private use. -/
def suffix : Words → Bool
  | [] => true
  | [c] :: w :: rest =>
    if c = 'x' then privateTag ([c] :: w :: rest)
    else decide (alnum c) && body w && suffix (rest.dropWhile body)
  | _ => false
termination_by ws => ws.length
decreasing_by
  exact Nat.lt_of_le_of_lt (List.dropWhile_suffix body).length_le (by simp; omega)

private theorem sound (ws : Words) (ok : suffix ws = true) :
    ∃ (es : List Words) (p : Words), ws = es.flatten ++ p ∧
      (∀ e ∈ es, extension e) ∧ (p = [] ∨ privateUse p) := by
  rw [suffix.eq_def] at ok
  split at ok
  · exact ⟨[],[],rfl,by simp,.inl rfl⟩
  · rename_i c w rest
    split at ok
    · exact ⟨[],_,rfl,by simp,.inr ((privateTag_iff _).mp ok)⟩
    · rename_i hx
      obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨letter,word⟩ := Bool.and_eq_true_iff.mp first
      obtain ⟨es,p,eq,each,last⟩ := sound _ tail
      let e := [c] :: w :: rest.takeWhile body
      have he : extension e := by
        refine ⟨of_decide_eq_true letter,hx,by simp,?_⟩
        rw [List.forall_mem_cons]
        exact ⟨of_decide_eq_true word, fun t ht =>
          of_decide_eq_true (List.all_eq_true.mp List.all_takeWhile t ht)⟩
      refine ⟨e :: es,p,?_,List.forall_mem_cons.mpr ⟨he,each⟩,last⟩
      rw [List.flatten_cons,List.append_assoc,← eq]
      simp [e]
  · contradiction
termination_by ws.length
decreasing_by
  apply Nat.lt_of_le_of_lt (List.dropWhile_suffix body).length_le
  simp_all only [List.length_cons]
  omega

/-- Any parse of the rest begins at a subtag of length one or at
the end. This is the boundary needed for the greedy step. -/
private theorem boundary {es : List Words} {p : Words} (each : ∀ e ∈ es, extension e)
    (last : p = [] ∨ privateUse p) :
    (es.flatten ++ p).dropWhile body = es.flatten ++ p := by
  have stop (c : Char) : ¬ body [c] := by simp [body,token]
  cases es with
  | nil =>
    rcases last with rfl | h
    · rfl
    · unfold privateUse at h
      split at h
      · exact List.dropWhile_cons_of_neg (stop 'x')
      · contradiction
  | cons e es =>
    have h := each e (.head _)
    unfold extension at h
    split at h
    · exact List.dropWhile_cons_of_neg (stop _)
    · contradiction

private theorem complete (es : List Words) (p : Words) (each : ∀ e ∈ es, extension e)
    (last : p = [] ∨ privateUse p) : suffix (es.flatten ++ p) = true := by
  induction es with
  | nil =>
    change suffix p = true
    rcases last with rfl | h
    · rw [suffix]
    · have ok := (privateTag_iff _).mpr h
      unfold privateUse at h
      split at h
      · rename_i rest
        cases rest with
        | nil => exact (h.1 rfl).elim
        | cons w ws => rw [suffix,if_pos rfl]; exact ok
      · contradiction
  | cons e es ih =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp each
    unfold extension at h
    split at h
    · rename_i c rest
      obtain ⟨letter,hx,ne,all⟩ := h
      cases rest with
      | nil => contradiction
      | cons w ws =>
        obtain ⟨word,others⟩ := List.forall_mem_cons.mp all
        have more : ∀ u ∈ ws, body u = true := fun u m => decide_eq_true (others u m)
        rw [List.flatten_cons,List.append_assoc,List.cons_append,List.cons_append,
          suffix,if_neg hx,List.dropWhile_append_of_pos more,boundary tail last]
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true letter,decide_eq_true word⟩,ih tail⟩
    · contradiction

theorem suffix_iff (ws : Words) :
    suffix ws = true ↔ ∃ (es : List Words) (p : Words), ws = es.flatten ++ p ∧
      (∀ e ∈ es, extension e) ∧ (p = [] ∨ privateUse p) := by
  refine ⟨sound ws,?_⟩
  rintro ⟨es,p,rfl,each,last⟩
  exact complete es p each last

#guard suffix []
#guard suffix (parts "a-aa-2-abc-12345678-x-a-x")
#guard suffix (parts "u-ca-gregory-co-phonebk")
#guard suffix (parts "a-XX-a-zz")
#guard suffix (parts "x-a")
#guard !suffix (parts "a")
#guard !suffix (parts "a-x-aa")
#guard !suffix (parts "a-ab-b")
#guard !suffix (parts "a-ab-x")
#guard !suffix (parts "a-ab--cd")
#guard !suffix (parts "a-123456789")
#guard !suffix (parts "a-a!")
#guard !suffix (parts "aa-bb")
#guard privateTag (parts "X-a-X-12345678")
#guard !privateTag (parts "x")
#guard !privateTag (parts "x-123456789")
#guard !privateTag (parts "u-abc")

#print axioms privateTag_iff
#print axioms suffix_iff
end L4Factoidal.RDF.Bcp47.Check
