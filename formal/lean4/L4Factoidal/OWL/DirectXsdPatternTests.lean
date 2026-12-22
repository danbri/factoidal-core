/-
Controls for the XSD 1.1 Part 2 §4.3.4 and Appendix G grammar,
including expressions beyond the OWL finite pattern client.
-/
import L4Factoidal.OWL.JointXsdPattern

namespace L4Factoidal.OWL.DS.XsdPattern.Tests
open Pattern RdfBased.JointDatatypes

/-- The OWL string-pattern test uses this regular expression. -/
theorem two_words (s : String) : Matches "a(b|c)" s ↔ s = "ab" ∨ s = "ac" := by
  let q := Form.group ['a'] ['b','|','c'] []
  refine (language (q := q) (by decide +kernel) s).trans ?_
  rw [Form.group_iff,show ['b','|','c'].splitOn '|' = [['b'],['c']] by decide +kernel]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,rfl | rfl,h⟩
    · exact .inl (String.toList_inj.mp h)
    · exact .inr (String.toList_inj.mp h)
  · rintro (rfl | rfl)
    · exact ⟨['b'],.inl rfl,rfl⟩
    · exact ⟨['c'],.inr rfl,rfl⟩

/-- An arbitrary grammar extension gives the same two-word facet
on xsd:string under the joint Direct Semantics datatype map. -/
theorem two_word_facet (o : Options) (h : Interprets o.patterns.legal o.patterns.accepts)
    (s : String) (hs : Strings.Text s) :
    let e := (JointXsdPattern.laws o h).strings.encode
    (direct o).facet Pattern.iri (e (.text "a(b|c)")) (e (.text s)) ↔ s = "ab" ∨ s = "ac" := by
  let q := Form.group ['a'] ['b','|','c'] []
  have ok : q.legal := by decide +kernel
  exact ((JointXsdPattern.laws o h).facet ok hs).trans
    ((language ok s).symm.trans (two_words s))

theorem no_substring :
    ¬ Matches "a(b|c)" "xab" ∧ ¬ Matches "a(b|c)" "acx" := by
  simp [two_words]

/-- The empty expression denotes exactly the empty word. -/
theorem epsilon (s : String) : Matches "" s ↔ s = "" := by
  have d : Derives .expression [] (literal []) := .single .empty
  exact (d.matches s).trans (String.toList_inj (s₁ := s) (s₂ := ""))

/-- Consecutive and final alternatives can denote the empty word. -/
theorem alternatives (s : String) : Matches "λ||" s ↔ s = "λ" ∨ s = "" := by
  refine (language (q := .branches ['λ','|','|']) (by decide +kernel) s).trans ?_
  rw [Form.branches_iff,show ['λ','|','|'].splitOn '|' = [['λ'],[],[]] by decide +kernel]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self]
  exact or_congr (String.toList_inj (s₂ := "λ")) (String.toList_inj (s₂ := ""))

theorem anchors_are_characters (s : String) : Matches "^$" s ↔ s = "^$" := by
  have d := word (x := ['^','$']) (by decide +kernel)
  exact ((Derives.single d).matches s).trans (String.toList_inj (s₂ := "^$"))

private theorem one {x X} (d : Derives .atom x X) (m : Modifier) :
    Derives .expression (x ++ m.mark) (m.apply X) := by
  have h := Derives.single (.cons d m .empty)
  rwa [List.append_nil,seq_right_id] at h

/-- [98] excludes CR and LF, even though these are XML characters. -/
theorem dot : Matches "." "雪" ∧ ¬ Matches "." "\n" ∧ ¬ Matches "." "\r" := by
  have d : Derives .expression ['.'] wildcard := one .dot .once
  refine ⟨(d.matches _).mpr ⟨'雪',by decide,by decide,rfl⟩,?_,?_⟩
  · intro h
    obtain ⟨c,_,hc,eq⟩ := (d.matches _).mp h
    exact hc.1 (List.cons.inj eq).1.symm
  · intro h
    obtain ⟨c,_,hc,eq⟩ := (d.matches _).mp h
    exact hc.2 (List.cons.inj eq).1.symm

/-- Independently derived, with nesting and all three modifiers.
A nullable operand of + or * may still match the empty word. -/
theorem nested :
    Matches "((a?)*)+" "" ∧ Matches "((a?)*)+" "aa" := by
  have a : Derives .atom ['a'] (character 'a') := .plain (by decide)
  have opt := one a .optional
  have many := one (.group opt) .star
  have d := one (.group many) .plus
  constructor
  · exact (d.matches _).mpr ⟨[],[],⟨0,rfl⟩,⟨0,rfl⟩,rfl⟩
  · exact (d.matches _).mpr ⟨['a','a'],[],⟨2,['a'],['a'],.inr rfl,
      ⟨['a'],[],.inr rfl,rfl,rfl⟩,rfl⟩,⟨0,rfl⟩,rfl⟩

/-- The previously supplied finite-language witness does not satisfy
the stronger grammar condition. Thus the bridge is one-way. -/
theorem strict_extension :
    Supports fragment ∧ ¬ Interprets fragment.legal fragment.accepts := by
  refine ⟨fragment_supports,?_⟩
  intro h
  have a : Derives .atom ['a'] (character 'a') := .plain (by decide)
  obtain ⟨q,ok,render⟩ := (h (one a .star)).1
  have eq : q.render = ['a','*'] := by
    have h := congrArg String.toList render
    simp only [String.toList_ofList] at h
    exact h
  cases q with
  | branches body =>
    change body = _ at eq
    subst body
    exact (by decide +kernel : ¬ (Form.branches ['a','*']).legal) ok
  | group pre body post =>
    have yes : '(' ∈ (Form.group pre body post).render := by simp [Form.render]
    rw [eq] at yes
    contradiction

#print axioms two_words
#print axioms two_word_facet
#print axioms no_substring
#print axioms epsilon
#print axioms alternatives
#print axioms anchors_are_characters
#print axioms dot
#print axioms nested
#print axioms strict_extension
end L4Factoidal.OWL.DS.XsdPattern.Tests
