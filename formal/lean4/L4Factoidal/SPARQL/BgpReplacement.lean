/-
SPARQL 1.2 Query, 22 December 2026 Working Draft, §§18.3.2.2 and 18.4.1.
https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#replaceBlankNodes

Relate a BGP with blank labels to its image under a fresh-variable
assignment. The assignment is supplied by the surrounding query.
No name encoding, ordering of patterns or row layout is required.
-/
import L4Factoidal.SPARQL.BgpSemantics

namespace L4Factoidal.SPARQL.BgpSpec.Replacement
open L4Factoidal.RDF BagSpec Semantics

def slot (fresh : BNodeId → String) : Slot → Slot
  | .blank b => .var (fresh b)
  | s => s

def pattern (fresh : BNodeId → String) (p : Pattern) : Pattern :=
  ⟨slot fresh p.s,p.p,slot fresh p.o⟩

def translate (fresh : BNodeId → String) (ps : PatternSet) : PatternSet :=
  ⟨fun q => ∃ p ∈ ps, pattern fresh p = q⟩

/-- Sufficient local consequence of a choice fresh for the whole query.
Only values on labels in the BGP appear in its translation. -/
def Fresh (fresh : BNodeId → String) (ps : PatternSet) : Prop :=
  (∀ x y, fresh x = fresh y → x = y) ∧ ∀ x p, p ∈ ps → ¬ p.usesVar (fresh x)

/-- Separate the generated variables from the remaining variables. -/
def Extends (fresh : BNodeId → String) (μ : Mapping) (σ : Assignment) (ν : Mapping) : Prop :=
  (∀ b, ν.value (fresh b) = σ b) ∧ (∀ v, (∀ b, fresh b ≠ v) → ν.value v = μ.value v)

theorem finite (fresh : BNodeId → String) {ps : PatternSet}
    (h : ∃ xs : List Pattern, ∀ p ∈ ps, p ∈ xs) :
    ∃ xs : List Pattern, ∀ p ∈ translate fresh ps, p ∈ xs := by
  obtain ⟨xs,hx⟩ := h
  refine ⟨xs.map (pattern fresh),?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact List.mem_map_of_mem (hx p hp)

theorem blank_free (fresh : BNodeId → String) (ps : PatternSet) (b : BNodeId) :
    ¬ ∃ q ∈ translate fresh ps, q.usesBlank b := by
  have clear (s : Slot) : slot fresh s ≠ .blank b := by cases s <;> simp [slot]
  rintro ⟨_,⟨p,_,rfl⟩,used⟩
  exact used.elim (clear p.s) (clear p.o)

private theorem slot_var (fresh : BNodeId → String) (s : Slot) (v : String) :
    slot fresh s = .var v ↔ s = .var v ∨ ∃ b, fresh b = v ∧ s = .blank b := by
  cases s <;> simp [slot]

theorem uses_var_iff (fresh : BNodeId → String) (ps : PatternSet) (v : String) :
    (∃ q ∈ translate fresh ps, q.usesVar v) ↔
    (∃ p ∈ ps, p.usesVar v) ∨ ∃ b, fresh b = v ∧ ∃ p ∈ ps, p.usesBlank b := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,used⟩
    simp only [pattern,Pattern.usesVar,slot_var] at used
    rcases used with (hs | ⟨b,hb,hs⟩) | hv | ho | ⟨b,hb,ho⟩
    · exact .inl ⟨p,hp,.inl hs⟩
    · exact .inr ⟨b,hb,p,hp,.inl hs⟩
    · exact .inl ⟨p,hp,.inr (.inl hv)⟩
    · exact .inl ⟨p,hp,.inr (.inr ho)⟩
    · exact .inr ⟨b,hb,p,hp,.inr ho⟩
  · rintro (⟨p,hp,used⟩ | ⟨b,rfl,p,hp,used⟩)
    · refine ⟨_,⟨p,hp,rfl⟩,?_⟩
      rcases used with hs | hv | ho <;> simp [pattern,Pattern.usesVar,slot, *]
    · refine ⟨_,⟨p,hp,rfl⟩,?_⟩
      rcases used with hs | ho <;> simp [pattern,Pattern.usesVar,slot, *]

variable {fresh : BNodeId → String} {ps : PatternSet} {g : GraphDen} {μ ν : Mapping}
  {σ : Assignment}

private theorem domains (hf : Fresh fresh ps) (ambient : ∀ b, μ.value (fresh b) = none)
    (joined : Extends fresh μ σ ν) :
    (∀ v, (ν.value v).isSome = true ↔ ∃ p ∈ translate fresh ps, p.usesVar v) ↔
    (∀ v, (μ.value v).isSome = true ↔ ∃ p ∈ ps, p.usesVar v) ∧
    (∀ b, (σ b).isSome = true ↔ ∃ p ∈ ps, p.usesBlank b) := by
  have orig (b) : ¬ ∃ p ∈ ps, p.usesVar (fresh b) :=
    fun ⟨p,hp,h⟩ => hf.2 b p hp h
  have hidden (b) : (∃ q ∈ translate fresh ps, q.usesVar (fresh b)) ↔
      ∃ p ∈ ps, p.usesBlank b := by
    rw [uses_var_iff,or_iff_right (orig b)]
    exact ⟨fun ⟨x,e,h⟩ => hf.1 x b e ▸ h,fun h => ⟨b,rfl,h⟩⟩
  have visible (v) (hv : ∀ b, fresh b ≠ v) :
      (∃ q ∈ translate fresh ps, q.usesVar v) ↔ ∃ p ∈ ps, p.usesVar v := by
    rw [uses_var_iff]
    exact or_iff_left (fun ⟨b,e,_⟩ => hv b e)
  constructor
  · intro all
    constructor
    · intro v
      by_cases h : ∃ b, fresh b = v
      · obtain ⟨b,rfl⟩ := h
        simp [ambient,orig b]
      · have hv : ∀ b, fresh b ≠ v := fun b e => h ⟨b,e⟩
        rw [← joined.2 v hv,all,visible v hv]
    · intro b
      rw [← joined.1 b,all,hidden]
  · rintro ⟨vars,blanks⟩ v
    by_cases h : ∃ b, fresh b = v
    · obtain ⟨b,rfl⟩ := h
      rw [joined.1,blanks,hidden]
    · have hv : ∀ b, fresh b ≠ v := fun b e => h ⟨b,e⟩
      rw [joined.2 v hv,vars,visible v hv]

private theorem instantiated (hf : Fresh fresh ps) (joined : Extends fresh μ σ ν)
    {p : Pattern} (hp : p ∈ ps) (t : Triple) :
    Instance ν (fun _ => none) (pattern fresh p) t ↔ Instance μ σ p t := by
  have varEq (v : String) (used : p.usesVar v) : ν.value v = μ.value v :=
    joined.2 v fun b e => hf.2 b p hp (e.symm ▸ used)
  have same (s : Slot) (pos : ∀ v, s = .var v → p.usesVar v) :
      denote ν (fun _ => none) (slot fresh s) = denote μ σ s := by
    cases s with
    | blank b => exact joined.1 b
    | var v => exact varEq v (pos v rfl)
    | _ => rfl
  simp only [Instance,pattern,same p.s (fun _ h => .inl h),
    same p.o (fun _ h => .inr (.inr h))]
  cases e : p.p with
  | inl => rfl
  | inr v => simp only [varEq v (.inr (.inl e))]

/-- The same graph witnesses the same instantiated triples, with
the generated names carrying exactly the RDF instance assignment. -/
theorem witness_iff (hf : Fresh fresh ps) (ambient : ∀ b, μ.value (fresh b) = none)
    (joined : Extends fresh μ σ ν) :
    Witness (translate fresh ps) g ν (fun _ => none) ↔ Witness ps g μ σ := by
  constructor
  · rintro ⟨dom,_,matched⟩
    obtain ⟨vars,blanks⟩ := (domains hf ambient joined).mp dom
    refine ⟨vars,blanks,fun p hp => ?_⟩
    obtain ⟨t,ht,h⟩ := matched _ ⟨p,hp,rfl⟩
    exact ⟨t,ht,(instantiated hf joined hp t).mp h⟩
  · rintro ⟨vars,blanks,matched⟩
    refine ⟨(domains hf ambient joined).mpr ⟨vars,blanks⟩,?_,?_⟩
    · intro b
      exact iff_of_false (by simp) (blank_free fresh ps b)
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨t,ht,h⟩ := matched p hp
      exact ⟨t,ht,(instantiated hf joined hp t).mpr h⟩

#print axioms finite
#print axioms blank_free
#print axioms uses_var_iff
#print axioms witness_iff
end L4Factoidal.SPARQL.BgpSpec.Replacement
