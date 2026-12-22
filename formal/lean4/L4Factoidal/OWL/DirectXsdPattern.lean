/-
XSD 1.1 Part 2 §4.3.4.4 and Appendix G, productions [64]–[67],
[72]–[74] and [98]. https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#regexs

A derivation relates a spelling to a language of complete words. This
sublanguage allows arbitrary nesting of groups, alternatives, normal
characters, the dot wildcard and the three single-symbol quantifiers.
Numeric quantities, backslash escapes and bracketed classes are outside the
sublanguage. No parser or matching algorithm is assumed.
-/
import L4Factoidal.OWL.PatternForm

namespace L4Factoidal.OWL.DS.XsdPattern
open Pattern

/-- Either no quantifier or a single-symbol quantifier, [66]–[67]. -/
inductive Modifier where
  | once | optional | star | plus

def Modifier.mark : Modifier → List Char
  | .once => []
  | .optional => ['?']
  | .star => ['*']
  | .plus => ['+']

def Modifier.apply : Modifier → Language → Language
  | .once => id
  | .optional => Pattern.optional
  | .star => Pattern.star
  | .plus => Pattern.plus

inductive Part where
  | expression | branch | atom

/-- Productions [64] and [65] use a possibly empty *first* branch,
followed by zero or more alternatives. The piece in [66] is the atom
and its modifier together. Only parentheses can turn a whole regular
expression into an atom. -/
inductive Derives : Part → List Char → Language → Prop where
  | plain {c} (ok : normal c) : Derives .atom [c] (character c)
  | dot : Derives .atom ['.'] wildcard
  | group {x X} (inside : Derives .expression x X) :
      Derives .atom ('(' :: (x ++ [')'])) X
  | empty : Derives .branch [] (literal [])
  | cons {x y X Y} (atom : Derives .atom x X) (m : Modifier) (tail : Derives .branch y Y) :
      Derives .branch (x ++ (m.mark ++ y)) (seq (m.apply X) Y)
  | single {x X} (first : Derives .branch x X) : Derives .expression x X
  | alt {x y X Y} (first : Derives .branch x X) (rest : Derives .expression y Y) :
      Derives .expression (x ++ '|' :: y) (union X Y)

namespace Derives

variable {k : Part} {x y : List Char} {X Y : Language}

theorem xml (h : Derives k x X) : ∀ c ∈ x, Strings.XmlChar c := by
  induction h with
  | plain ok => exact List.forall_mem_singleton.mpr ok.1
  | dot => decide
  | group _ ih =>
    rw [List.forall_mem_cons,List.forall_mem_append]
    exact ⟨by decide,ih,by decide⟩
  | empty => simp
  | cons _ m _ atom tail =>
    rw [List.forall_mem_append,List.forall_mem_append]
    exact ⟨atom,by cases m <;> decide,tail⟩
  | single _ ih => exact ih
  | alt _ _ first rest =>
    rw [List.forall_mem_append,List.forall_mem_cons]
    exact ⟨first,by decide,rest⟩

/-! ## Uniqueness of a denoted language

An expression can end at the end of the input or before a closing
parenthesis. A branch can also end before a bar. Comparing derivations
on a common input shows that they leave exactly the same remainder.
-/

private def EndOf : Part → List Char → Prop
  | .atom,_ => True
  | _,[] => True
  | .expression,c :: _ => c = ')'
  | .branch,c :: _ => c = ')' ∨ c = '|'

private theorem branch_end {s} (h : EndOf .expression s) : EndOf .branch s := by
  cases s
  · trivial
  · exact Or.inl h

private theorem not_end (h : Derives .atom x X) (s : List Char) :
    ¬ EndOf .branch (x ++ s) := by
  cases h with
  | plain ok =>
    rintro (eq | eq)
    · exact normal_ne_right ok eq
    · exact ok.2 (by simp [eq])
  | dot => simp [EndOf]
  | group => simp [EndOf]

private def Unmarked : List Char → Prop
  | [] => True
  | c :: _ => c ∉ ['?','*','+']

private theorem unmarked (h : Derives .branch x X) {s} (e : EndOf .branch s) :
    Unmarked (x ++ s) := by
  cases h with
  | empty =>
    cases s with
    | nil => trivial
    | cons c s => rcases e with rfl | rfl <;> simp [Unmarked]
  | cons h _ _ =>
    cases h with
    | plain ok => exact fun p => ok.2 (by simp at p; rcases p with rfl|rfl|rfl <;> simp)
    | dot => simp [Unmarked]
    | group => simp [Unmarked]

private theorem same_mark {a b : Modifier} {s t : List Char}
    (hs : Unmarked s) (ht : Unmarked t) (h : a.mark ++ s = b.mark ++ t) :
    a = b ∧ s = t := by
  cases a <;> cases b <;> simp [Modifier.mark] at h ⊢
  all_goals first | exact h | subst s; simp [Unmarked] at hs | subst t; simp [Unmarked] at ht

private theorem compare (left : Derives k x X) :
    ∀ {y Y}, Derives k y Y → ∀ s t, EndOf k s → EndOf k t →
      x ++ s = y ++ t → X = Y ∧ s = t := by
  induction left with
  | plain ok =>
    intro _ _ r s t _ _ eq
    cases r with
    | plain => obtain ⟨rfl,rfl⟩ := List.cons.inj eq; exact ⟨rfl,rfl⟩
    | dot => exact (ok.2 (by simp [(List.cons.inj eq).1])).elim
    | group => exact (normal_ne_left ok (List.cons.inj eq).1).elim
  | dot =>
    intro _ _ r s t _ _ eq
    cases r with
    | plain ok => exact (ok.2 (by simp [(List.cons.inj eq).1.symm])).elim
    | dot => exact ⟨rfl,(List.cons.inj eq).2⟩
    | group => simp at eq
  | group _ inner =>
    intro _ _ r s t _ _ eq
    cases r with
    | plain ok => exact (normal_ne_left ok (List.cons.inj eq).1.symm).elim
    | dot => simp at eq
    | group d =>
      simp only [List.cons_append,List.append_assoc,List.cons.injEq,
        true_and] at eq
      obtain ⟨lang,tail⟩ := inner d (')' :: s) (')' :: t) rfl rfl eq
      exact ⟨lang,(List.cons.inj tail).2⟩
  | empty =>
    intro _ _ r s t es _ eq
    cases r with
    | empty => exact ⟨rfl,eq⟩
    | cons a _ _ =>
      simp only [List.nil_append,List.append_assoc] at eq
      exact (not_end a _ (eq ▸ es)).elim
  | cons a m rest atom tail =>
    intro _ _ r s t es et eq
    cases r with
    | empty =>
      simp only [List.nil_append,List.append_assoc] at eq
      exact (not_end a _ (eq.symm ▸ et)).elim
    | cons b n after =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl,remaining⟩ := atom b _ _ trivial trivial eq
      obtain ⟨rfl,next⟩ := same_mark (unmarked rest es) (unmarked after et) remaining
      obtain ⟨rfl,rfl⟩ := tail after _ _ es et next
      exact ⟨rfl,rfl⟩
  | single _ branch =>
    intro _ _ r s t es et eq
    cases r with
    | single d => exact branch d _ _ (branch_end es) (branch_end et) eq
    | alt d _ =>
      simp only [List.append_assoc,List.cons_append] at eq
      obtain ⟨_,rfl⟩ := branch d s ('|' :: _) (branch_end es) (Or.inr rfl) eq
      simp [EndOf] at es
  | alt _ _ branch rest =>
    intro _ _ r s t es et eq
    cases r with
    | single d =>
      simp only [List.append_assoc,List.cons_append] at eq
      obtain ⟨_,rfl⟩ := branch d ('|' :: _) t (Or.inr rfl) (branch_end et) eq
      simp [EndOf] at et
    | alt d e =>
      simp only [List.append_assoc,List.cons_append] at eq
      obtain ⟨rfl,tail⟩ := branch d ('|' :: _) ('|' :: _) (Or.inr rfl) (Or.inr rfl) eq
      obtain ⟨rfl,rfl⟩ := rest e _ _ es et (List.cons.inj tail).2
      exact ⟨rfl,rfl⟩

theorem unique (a : Derives .expression x X) (b : Derives .expression x Y) : X = Y :=
  (compare a b [] [] trivial trivial rfl).1

end Derives

/-! ## Interpretation of the XSD spelling

The character sequence of the entire literal must belong to the
denoted language (§4.3.4.4). No implicit substring search is involved.
A schema's set of expressions adds one such obligation per member.
-/

def Legal (r : String) : Prop := ∃ L, Derives .expression r.toList L

def Matches (r s : String) : Prop :=
  ∃ L, Derives .expression r.toList L ∧ L s.toList

theorem Derives.matches {x X} (d : Derives .expression x X) (s : String) :
    Matches (String.ofList x) s ↔ X s.toList := by
  simp only [Matches,String.toList_ofList]
  exact ⟨fun ⟨_,e,mem⟩ => e.unique d ▸ mem,fun mem => ⟨_,d,mem⟩⟩

/-- A larger language can also cover other productions. For each
derivable grammar expression it must admit that spelling and give
its prescribed language on XML strings. -/
def Interprets (legal : String → Prop) (accepts : String → String → Prop) : Prop :=
  ∀ {x L}, Derives .expression x L →
    legal (String.ofList x) ∧ ∀ s, Strings.Text s → (accepts (String.ofList x) s ↔ L s.toList)

theorem interprets : Interprets Legal Matches := by
  intro x L d
  exact ⟨⟨L,by rw [String.toList_ofList]; exact d⟩,fun s _ => d.matches s⟩

/-! ## Embedding the OWL client's finite pattern fragment

Derive every normal-character branch one atom at a time. Use [64]
at the bars and [72] at the parentheses. The language at the root
of each derivation is exactly the one previously assigned by Form.
-/

private theorem prepend {pre tail : List Char} {Y : Language}
    (hp : ∀ c ∈ pre, normal c) (d : Derives .branch tail Y) :
    Derives .branch (pre ++ tail) (seq (literal pre) Y) := by
  induction pre with
  | nil => rw [seq_left_id]; exact d
  | cons c pre ih =>
    have atom : Derives .atom [c] (character c) := .plain (hp c (.head _))
    have h := Derives.cons atom .once (ih (fun a m => hp a (.tail _ m)))
    change Derives .branch _ (seq (literal [c]) (seq (literal pre) Y)) at h
    rw [← seq_assoc,seq_literal] at h
    exact h

theorem word {x : List Char} (h : ∀ c ∈ x, normal c) :
    Derives .branch x (literal x) := by
  simpa only [List.append_nil,seq_right_id] using prepend h .empty

private theorem words {x : List Char} (h : ∀ c ∈ x, normal c ∨ c = '|') :
    ∀ w ∈ x.splitOn '|', ∀ c ∈ w, normal c := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have tail := ih (fun c m => h c (.tail _ m))
    rw [List.splitOn_cons_eq_if_modifyHead]
    rcases h a (.head _) with n | rfl
    · have ne : a ≠ '|' := by intro eq; exact n.2 (by simp [eq])
      obtain ⟨w,ws,eq⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil '|' x)
      rw [eq,List.forall_mem_cons] at tail
      rw [if_neg (mt beq_iff_eq.mp ne),eq,List.modifyHead_cons,List.forall_mem_cons,
        List.forall_mem_cons]
      exact ⟨⟨n,tail.1⟩,tail.2⟩
    · simpa using tail

private theorem joined (xs : List (List Char)) (ne : xs ≠ [])
    (h : ∀ w ∈ xs, ∀ c ∈ w, normal c) :
    Derives .expression (['|'].intercalate xs) (alternatives (xs.map literal)) := by
  induction xs with
  | nil => contradiction
  | cons w ws ih =>
    have first := word (h w (.head _))
    cases ws with
    | nil =>
      rw [List.intercalate_singleton,List.map_singleton]
      change Derives .expression w (regExp (literal w) [])
      rw [regExp_single]
      exact .single first
    | cons b bs =>
      rw [List.intercalate_cons_cons,List.append_assoc,List.singleton_append,List.map_cons,
        alternatives_cons]
      exact .alt first (ih (by simp) (fun u m => h u (.tail _ m)))

private theorem branches {x : List Char} (h : ∀ c ∈ x, normal c ∨ c = '|') :
    Derives .expression x (alternatives ((x.splitOn '|').map literal)) := by
  have d := joined _ (List.splitOn_ne_nil '|' x) (words h)
  rwa [List.intercalate_splitOn] at d

theorem translate {q : Form} (hq : q.legal) :
    Derives .expression q.render q.language := by
  cases q with
  | branches x => exact branches hq
  | group pre body post =>
    have d := prepend hq.1 (.cons (.group (branches hq.2.1)) .once (word hq.2.2))
    rw [Form.language,seq_assoc]
    apply Derives.single
    simpa only [Form.render,Modifier.mark,Modifier.apply,List.nil_append,List.cons_append,
      List.append_assoc,id_eq] using d

theorem language {q : Form} (hq : q.legal) (s : String) :
    Matches (String.ofList q.render) s ↔ q.language s.toList :=
  (translate hq).matches s

#print axioms Derives.unique
#print axioms interprets
#print axioms translate
#print axioms language
end L4Factoidal.OWL.DS.XsdPattern
