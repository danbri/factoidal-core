/-
Propositional consequences of equations at one resource. These are
checker utilities, independent of any particular interpretation.
-/
import L4Factoidal.OWL.RdfBased.ClauseCheck

namespace L4Factoidal.OWL.RdfBased.ClauseMap
open ClauseCheck
variable {α β : Type}

@[simp] theorem true_cons (v : α → Prop) (a : α) (s : Bool) (ls : Clause α) :
    TrueAt v ((a,s)::ls) ↔ (v a ↔ s = true) ∨ TrueAt v ls := by simp [TrueAt]

@[simp] theorem true_nil (v : α → Prop) : ¬ TrueAt v [] := by simp [TrueAt]

@[simp] theorem true_map (v : α → Prop) (s : Bool) (ks : List α) :
    TrueAt v (ks.map fun k => (k,s)) ↔ ∃ k ∈ ks, (v k ↔ s = true) := by
  constructor
  · rintro ⟨l,hl,ok⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact ⟨j,hj,ok⟩
  · rintro ⟨j,hj,ok⟩
    exact ⟨_,List.mem_map_of_mem hj,ok⟩

def join (k : α) (ks : List α) : List (Clause α) :=
  ((k,false) :: ks.map (fun x => (x,true))) :: ks.map (fun x => [(x,false),(k,true)])

theorem join_sound {k : α} {ks : List α} (v : α → Prop)
    (h : v k ↔ ∃ j ∈ ks, v j) : ∀ c ∈ join k ks, TrueAt v c := by
  intro c mem
  simp [join] at mem
  rcases mem with rfl | ⟨j,hj,rfl⟩
  · simp only [true_cons, true_map]
    by_cases hk : v k
    · obtain ⟨j,hj,val⟩ := h.mp hk
      exact Or.inr ⟨j,hj,by simp [val]⟩
    · exact Or.inl (by simp [hk])
  · by_cases val : v j
    · simp [h.mpr ⟨j,hj,val⟩]
    · simp [val]

def apart (x y : α) : Clause α := [(x,false),(y,false)]

theorem apart_sound (v : α → Prop) {x y : α}
    (h : v x → v y → False) : TrueAt v (apart x y) := by
  by_cases hx : v x
  · have hy : ¬ v y := h hx
    simp [apart, hy]
  · simp [apart, hx]

def meet (k : α) (ks : List α) : List (Clause α) :=
  ((k,true) :: ks.map (fun x => (x,false))) :: ks.map (fun x => [(k,false),(x,true)])

theorem meet_sound {k : α} {ks : List α} (v : α → Prop)
    (h : v k ↔ ∀ j ∈ ks, v j) : ∀ c ∈ meet k ks, TrueAt v c := by
  intro c mem
  simp [meet] at mem
  rcases mem with rfl | ⟨j,hj,rfl⟩
  · simp only [true_cons, true_map]
    by_cases hk : v k
    · exact Or.inl (by simp [hk])
    · right
      apply Classical.byContradiction
      intro bad
      apply hk
      apply h.mpr
      intro j hj
      apply Classical.byContradiction
      intro val
      exact bad ⟨j,hj,by simp [val]⟩
  · by_cases hk : v k
    · simp [h.mp hk j hj]
    · simp [hk]

def implies (x y : α) : Clause α := [(x,false),(y,true)]

theorem implies_sound (v : α → Prop) {x y : α}
    (h : v x → v y) : TrueAt v (implies x y) := by
  by_cases hx : v x
  · simp [implies, h hx]
  · simp [implies, hx]

def equiv (x y : α) := [implies x y, implies y x]

theorem equiv_sound (v : α → Prop) {x y : α}
    (h : v x ↔ v y) : ∀ c ∈ equiv x y, TrueAt v c := by
  intro c mem
  simp [equiv] at mem
  rcases mem with rfl | rfl
  · exact implies_sound v h.mp
  · exact implies_sound v h.mpr

def opposite (x y : α) := [apart x y, [(x,true),(y,true)]]

theorem opposite_sound (v : α → Prop) {x y : α}
    (h : v x ↔ ¬ v y) : ∀ c ∈ opposite x y, TrueAt v c := by
  intro c mem
  simp [opposite] at mem
  rcases mem with rfl | rfl
  · exact apart_sound v h.mp
  · by_cases hy : v y <;> simp [h,hy]

def lift (f : α → β) (cs : List (Clause α)) : List (Clause β) :=
  cs.map fun c => c.map fun l => (f l.1,l.2)

theorem lift_sound (w : β → Prop) {f : α → β} {cs : List (Clause α)}
    (sat : ∀ c ∈ cs, TrueAt (w ∘ f) c) : ∀ c ∈ lift f cs, TrueAt w c := by
  intro c mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  obtain ⟨l,hl,ok⟩ := sat d hd
  exact ⟨_, List.mem_map_of_mem hl, ok⟩

#print axioms join_sound
#print axioms apart_sound
#print axioms meet_sound
#print axioms implies_sound
#print axioms equiv_sound
#print axioms opposite_sound
#print axioms lift_sound
end L4Factoidal.OWL.RdfBased.ClauseMap
