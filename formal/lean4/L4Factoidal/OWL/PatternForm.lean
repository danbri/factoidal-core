/-
XSD 1.1 Part 2 Appendix G, productions [64]–[66], [72] and [73].
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#regexs

A finite fragment of the surface grammar. Each branch consists of
normal characters only. One group of alternatives may occur between
a literal prefix and suffix. Empty alternatives are allowed. Escapes,
quantifiers, character classes and further grouping are outside this
fragment. Failure to belong to it does not imply a malformed pattern.
-/
import L4Factoidal.OWL.PatternLanguage

namespace L4Factoidal.OWL.DS.Pattern

theorem normal_ne_left {c : Char} (h : normal c) : c ≠ '(' := by
  rintro rfl
  exact h.2 (by simp)

theorem normal_ne_right {c : Char} (h : normal c) : c ≠ ')' := by
  rintro rfl
  exact h.2 (by simp)

inductive Form where
  | branches (body : List Char)
  | group (pre body post : List Char)
  deriving DecidableEq, Repr

namespace Form

def render : Form → List Char
  | .branches body => body
  | .group pre body post => pre ++ '(' :: (body ++ ')' :: post)

def legal : Form → Prop
  | .branches body => ∀ c ∈ body, normal c ∨ c = '|'
  | .group pre body post =>
    (∀ c ∈ pre, normal c) ∧ (∀ c ∈ body, normal c ∨ c = '|') ∧ ∀ c ∈ post, normal c

instance (p : Form) : Decidable p.legal := by
  cases p <;> unfold legal <;> infer_instance

/-- XSD matches the entire input. The alternatives are a union of
singleton languages, including the empty word for an empty branch. -/
def language : Form → Language
  | .branches body => alternatives ((body.splitOn '|').map literal)
  | .group pre body post =>
    seq (seq (literal pre) (alternatives ((body.splitOn '|').map literal))) (literal post)

theorem branches_iff (body s : List Char) :
    (Form.branches body).language s ↔ s ∈ body.splitOn '|' := by
  constructor
  · rintro ⟨_, h, word⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact word.symm ▸ hx
  · exact fun h => ⟨literal s, List.mem_map_of_mem h, rfl⟩

theorem group_iff (pre body post s : List Char) :
    (Form.group pre body post).language s ↔ ∃ x ∈ body.splitOn '|', s = pre ++ x ++ post := by
  constructor
  · rintro ⟨a, b, ⟨c, x, hc, hx, ha⟩, hb, hs⟩
    change c = pre at hc
    change b = post at hb
    exact ⟨x, (branches_iff body _).mp hx, by rw [hs, ha, hc, hb]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, post, ⟨pre, x, rfl, (branches_iff body _).mpr hx, rfl⟩, rfl, rfl⟩

private theorem delimiter {c : Char} {a b u v : List Char} (ha : c ∉ a) (hb : c ∉ b)
    (eq : a ++ c :: u = b ++ c :: v) : a = b ∧ u = v := by
  have scan {xs : List Char} (h : c ∉ xs) : ∀ x ∈ xs, (x != c) = true := by
    intro x mem
    exact bne_iff_ne.mpr (fun e => h (e ▸ mem))
  have same := congrArg (List.takeWhile (· != c)) eq
  rw [List.takeWhile_append_of_pos (scan ha), List.takeWhile_append_of_pos (scan hb)] at same
  simp at same
  subst b
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left eq)).2⟩

private theorem no_left {body : List Char} (ok : (branches body).legal) : '(' ∉ body := by
  intro h
  rcases ok '(' h with n | pipe
  · exact normal_ne_left n rfl
  · contradiction

private theorem no_right {body : List Char} (ok : (branches body).legal) : ')' ∉ body := by
  intro h
  rcases ok ')' h with n | pipe
  · exact normal_ne_right n rfl
  · contradiction

/-- A legal spelling has a unique decomposition in this fragment.
An opening parenthesis identifies the grouped form and uniquely ends
its prefix. The next closing parenthesis uniquely ends the body. -/
theorem injective {p q : Form} (hp : p.legal) (hq : q.legal)
    (h : p.render = q.render) : p = q := by
  cases p <;> cases q <;> simp only [render] at h
  · exact congrArg branches h
  · exact False.elim (no_left hp (by rw [h]; simp))
  · exact False.elim (no_left hq (by rw [← h]; simp))
  · obtain ⟨rfl, tail⟩ := delimiter (fun m => normal_ne_left (hp.1 _ m) rfl)
      (fun m => normal_ne_left (hq.1 _ m) rfl) h
    obtain ⟨rfl, rfl⟩ := delimiter (no_right hp.2.1) (no_right hq.2.1) tail
    rfl

private theorem body_text {body : List Char} (ok : (branches body).legal) :
    ∀ c ∈ body, Strings.XmlChar c := by
  intro c hc
  rcases ok c hc with n | rfl
  · exact n.1
  · decide

theorem text {p : Form} (hp : p.legal) : Strings.Text (String.ofList p.render) := by
  unfold Strings.Text
  rw [String.toList_ofList]
  cases p with
  | branches => exact body_text hp
  | group pre body post =>
    rw [render, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_append,
      List.forall_mem_cons]
    exact ⟨fun c m => (hp.1 c m).1, by decide, body_text hp.2.1, by decide,
      fun c m => (hp.2.2 c m).1⟩

#print axioms branches_iff
#print axioms group_iff
#print axioms injective
#print axioms text

end Form
end L4Factoidal.OWL.DS.Pattern
