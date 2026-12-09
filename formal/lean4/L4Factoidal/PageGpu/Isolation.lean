/-
L4Factoidal.PageGpu.Isolation: the objects that page GPU commands name.
Issue https://github.com/danbri/factoidal-core/issues/1577 (statements), for
https://github.com/danbri/factoidal-core/issues/1311 (page WebGL and WebGPU in the native
hosts). Record: docs/designissues/2026-11-08-page-gpu.md, section 4.7.

The native hosts (the Rust desktop host and the iOS and Android view host) replay the host
commands of `run` on their GPU device, one object table per page
(`labs/demos/foafnaut/native-renderer/src/page_gpu.rs`). These theorems are about the
commands that reach that replay. They say nothing about the replay itself.

- `safe_uses_owned`: every object that an emitted command uses is in the page's table.
- `run_names_page`: every object that a run's commands name is of the run's page.
- `run_isolated`: two pages never name the same host object.
- `destroyed_not_used`: an object is not used after its destroy is accepted.
- `run_reads_page`: every readback is of the page's own buffer.
-/
import L4Factoidal.PageGpu.Theorems

namespace L4Factoidal.PageGpu

/-! ## The objects a command names -/

/-- The objects a draw uses: its pipeline, its bind group and its vertex buffers. -/
def HostDraw.gids (d : HostDraw) : List Gid := d.pipeline :: (d.bind.toList ++ d.vbufs)

/-- The objects a dispatch uses: its pipeline and its bind group. -/
def HostDispatch.gids (d : HostDispatch) : List Gid := d.pipeline :: d.bind.toList

/-- The object a command makes. `clearBuffer` is here too: it names the buffer that the
`createBuffer` of the same step makes (`plan_createBuffer_clears`), which is not yet in the
table that the final check reads. -/
def HostCmd.made : HostCmd → List Gid
  | .createCanvas g .. | .createBuffer g .. | .clearBuffer g _ | .createShader g _
  | .createPipeline g .. | .createBindGroup g .. | .createComputePipeline g ..
  | .createComputeBind g .. => [g]
  | _ => []

/-- The objects a command uses: every object it names that must already exist. -/
def HostCmd.uses : HostCmd → List Gid
  | .writeBuffer g .. | .destroy g | .readBuffer g .. => [g]
  | .createPipeline _ sh .. | .createComputePipeline _ sh .. => [sh]
  | .createBindGroup _ p b _ => [p, b]
  | .pass c _ ds => c :: ds.flatMap HostDraw.gids
  | .createComputeBind _ p es => p :: es.map (·.2.1)
  | .computePass ds => ds.flatMap HostDispatch.gids
  | .copyBuffer src _ dst .. => [src, dst]
  | _ => []

/-- Every object a command names. -/
def HostCmd.gids (c : HostCmd) : List Gid := c.made ++ c.uses

/-! ## The final check names only owned objects -/

theorem owned_page {s : State} {g : Gid} (h : owned s g = true) : g.page = s.page := by
  simp only [owned, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem fresh_page {s : State} {g : Gid} (h : fresh s g = true) : g.page = s.page := by
  simp only [fresh, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem mem_zip_of_length {α β : Type} :
    ∀ (as : List α) (bs : List β), as.length = bs.length → ∀ b ∈ bs, ∃ a, (a, b) ∈ as.zip bs
  | [], [], _, b, hb => by cases hb
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | a :: as, b' :: bs, h, b, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨a, by simp⟩
    · obtain ⟨a', ha'⟩ := mem_zip_of_length as bs h b hb
      exact ⟨a', by simp [ha']⟩

/-- Says: a draw that passes `drawSafe` uses only objects in the page's table. -/
theorem drawSafe_uses {s : State} {d : HostDraw} (h : drawSafe s d = true) :
    ∀ g ∈ d.gids, owned s g = true := by
  simp only [drawSafe, Bool.and_eq_true] at h
  obtain ⟨⟨hp, _⟩, hrest⟩ := h
  intro g hg
  simp only [HostDraw.gids, List.mem_cons, List.mem_append] at hg
  split at hrest
  · cases hrest
  · rename_i layouts u _
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrest
    obtain ⟨⟨hlen, hz⟩, hb⟩ := hrest
    rcases hg with rfl | hg | hg
    · exact hp
    · cases hd : d.bind with
      | none => simp [hd] at hg
      | some b =>
        simp only [hd, Option.toList_some, List.mem_singleton] at hg
        subst hg
        rw [hd] at hb
        cases u with
        | none => cases hb
        | some need =>
          simp only [Bool.and_eq_true] at hb
          exact hb.1
    · obtain ⟨l, hl⟩ := mem_zip_of_length layouts d.vbufs hlen g hg
      exact (hz (l, g) hl).1

theorem entriesOk_owned {s : State} {needs : List Wgsl.BindingNeed} {es : List (Nat × Gid × Nat)}
    (h : entriesOk s needs es = true) : ∀ e ∈ es, owned s e.2.1 = true := by
  simp only [entriesOk, Bool.and_eq_true, List.all_eq_true] at h
  intro e he
  have := h.2 e he
  simp only [bindEntryOk, Bool.and_eq_true] at this
  exact this.1

/-- Says: a dispatch that passes `dispatchSafe` uses only objects in the page's table. -/
theorem dispatchSafe_uses {s : State} {d : HostDispatch} (h : dispatchSafe s d = true) :
    ∀ g ∈ d.gids, owned s g = true := by
  simp only [dispatchSafe, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, hrest⟩ := h
  intro g hg
  simp only [HostDispatch.gids, List.mem_cons] at hg
  rcases hg with rfl | hg
  · exact hp
  · cases hd : d.bind with
    | none => simp [hd] at hg
    | some b =>
      simp only [hd, Option.toList_some, List.mem_singleton] at hg
      subst hg
      split at hrest
      · cases hrest
      · rename_i inv cost needs _
        simp only [Bool.and_eq_true] at hrest
        obtain ⟨_, hm⟩ := hrest
        rw [hd] at hm
        cases needs <;> (simp only [Bool.and_eq_true] at hm; exact hm.1)

/-- Kind: invariant of the final check.
Says: every object that a command uses (pipeline, shader, bind group, vertex buffer, canvas,
copy source and target, readback buffer, destroy target) is in the page's table before the
command, when the command passes `HostCmd.safe`. So a WebGL or WebGPU command never names an
object that the page has not made, or has deleted.
Does not say: that the host's object for that id is in a good state on the GPU (a host
compile error leaves it absent; the replay then skips the command). -/
theorem safe_uses_owned {s : State} {c : HostCmd} (h : c.safe s = true) :
    ∀ g ∈ c.uses, owned s g = true := by
  intro g hg
  cases c with
  | writeBuffer g' _ _ =>
    simp only [HostCmd.uses, List.mem_singleton] at hg; subst hg
    simp only [HostCmd.safe, Bool.and_eq_true] at h; exact h.1.1.1
  | destroy g' =>
    simp only [HostCmd.uses, List.mem_singleton] at hg; subst hg
    simpa [HostCmd.safe] using h
  | readBuffer g' _ _ =>
    simp only [HostCmd.uses, List.mem_singleton] at hg; subst hg
    simp only [HostCmd.safe, Bool.and_eq_true] at h; exact h.1
  | createPipeline _ sh _ _ _ _ =>
    simp only [HostCmd.uses, List.mem_singleton] at hg; subst hg
    simp only [HostCmd.safe, Bool.and_eq_true] at h; exact h.1.1.2
  | createComputePipeline _ sh _ _ =>
    simp only [HostCmd.uses, List.mem_singleton] at hg; subst hg
    simp only [HostCmd.safe, Bool.and_eq_true] at h; exact h.1.1.2
  | createBindGroup _ p b _ =>
    simp only [HostCmd.uses, List.mem_cons, List.not_mem_nil, or_false] at hg
    simp only [HostCmd.safe, Bool.and_eq_true] at h
    rcases hg with rfl | rfl
    · exact h.1.1.1.2
    · exact h.1.1.2
  | pass c _ ds =>
    simp only [HostCmd.uses, List.mem_cons, List.mem_flatMap] at hg
    simp only [HostCmd.safe, Bool.and_eq_true, List.all_eq_true] at h
    rcases hg with rfl | ⟨d, hd, hgd⟩
    · exact h.1.1.1
    · exact drawSafe_uses (h.2 d hd) g hgd
  | createComputeBind _ p es =>
    simp only [HostCmd.uses, List.mem_cons, List.mem_map] at hg
    simp only [HostCmd.safe, Bool.and_eq_true] at h
    obtain ⟨⟨_, hp⟩, hm⟩ := h
    rcases hg with rfl | ⟨e, he, rfl⟩
    · exact hp
    · split at hm
      · exact entriesOk_owned hm e he
      · cases hm
  | computePass ds =>
    simp only [HostCmd.uses, List.mem_flatMap] at hg
    simp only [HostCmd.safe, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨d, hd, hgd⟩ := hg
    exact dispatchSafe_uses (h.2 d hd) g hgd
  | copyBuffer src _ dst _ _ =>
    simp only [HostCmd.uses, List.mem_cons, List.not_mem_nil, or_false] at hg
    simp only [HostCmd.safe, Bool.and_eq_true] at h
    rcases hg with rfl | rfl
    · exact h.1.1.1.1.1.1
    · exact h.1.1.1.1.1.2
  | _ => simp [HostCmd.uses] at hg

/-- Says: the object a command makes (or clears in the step that makes it) is of the page. -/
theorem safe_made_page {s : State} {c : HostCmd} (h : c.safe s = true) :
    ∀ g ∈ c.made, g.page = s.page := by
  intro g hg
  cases c <;> simp only [HostCmd.made, List.mem_singleton, List.not_mem_nil] at hg <;>
    (try subst hg) <;> simp only [HostCmd.safe, Bool.and_eq_true, beq_iff_eq] at h
  all_goals first
    | exact h.1
    | exact fresh_page h.1
    | exact fresh_page h.1.1
    | exact fresh_page h.1.1.1
    | exact fresh_page h.1.1.1.1
    | exact fresh_page h.1.1.1.1.1
    | exact fresh_page h.1.1.1.1.1.1

/-- Says: every object that a command which passes the final check names is of the page. -/
theorem safe_gids_page {s : State} {c : HostCmd} (h : c.safe s = true) :
    ∀ g ∈ c.gids, g.page = s.page := by
  intro g hg
  simp only [HostCmd.gids, List.mem_append] at hg
  rcases hg with hg | hg
  · exact safe_made_page h g hg
  · exact owned_page (safe_uses_owned h g hg)

/-! ## Runs keep to their page -/

theorem apply_page {s s' : State} {ch : Change} (h : apply s ch = .ok s') : s'.page = s.page := by
  cases ch with
  | none => simp [apply] at h; subst h; rfl
  | add id o =>
    simp only [apply, add] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl
  | remove id => simp only [apply, Except.ok.injEq] at h; subst h; rfl
  | read t id size =>
    simp only [apply] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl
  | unmap id => simp only [apply, Except.ok.injEq] at h; subst h; rfl

/-- Says: an accepted step keeps the page number of the state. -/
theorem step_page {s s' : State} {c : Command} {out : List HostCmd}
    (h : step s c = .ok (s', out)) : s'.page = s.page := by
  obtain ⟨_, s'', _, _, _, ha, hs⟩ := step_ok h
  subst hs
  exact (apply_page ha : s''.page = s.page)

theorem foldl_names_page (page : Nat) (cs : List Command) :
    ∀ acc : State × List HostCmd, acc.1.page = page → (∀ x ∈ acc.2, ∀ g ∈ x.gids, g.page = page) →
      (cs.foldl stepOr acc).1.page = page ∧
      ∀ x ∈ (cs.foldl stepOr acc).2, ∀ g ∈ x.gids, g.page = page := by
  induction cs with
  | nil => intro acc hp hx; exact ⟨hp, hx⟩
  | cons c cs ih =>
    intro acc hp hx
    apply ih
    · unfold stepOr
      split
      · rename_i s' out hs; rw [step_page hs]; exact hp
      · exact hp
    · unfold stepOr
      split
      · rename_i s' out hs
        intro x hxm g hg
        simp only [List.mem_append] at hxm
        rcases hxm with hxm | hxm
        · exact hx x hxm g hg
        · rw [← hp]; exact safe_gids_page (step_safe hs x hxm) g hg
      · exact hx

/-- Kind: invariant. Says: a run keeps the page number of its start state. -/
theorem run_page (s : State) (cs : List Command) : (run s cs).1.page = s.page :=
  (foldl_names_page s.page cs (s, []) rfl (by simp)).1

/-- Kind: isolation.
Says: from any state, every object that any command of a run names (made, used, drawn
from, bound, copied, read back or destroyed) is of the run's page.
Does not say: that the host keeps one object table per page; that is host code
(`native-renderer/src/page_gpu.rs`, `page-gpu.mjs`), which these theorems do not cover. -/
theorem run_names_page (s : State) (cs : List Command) :
    ∀ x ∈ (run s cs).2, ∀ g ∈ x.gids, g.page = s.page :=
  (foldl_names_page s.page cs (s, []) rfl (by simp)).2

/-- Kind: isolation.
Says: the command streams of two pages (two tabs, or two pages in turn in one tab) never
name the same host object.
Does not say: anything about the browser's own objects (layer textures, the chrome, other
tabs' layers): they are not `Gid`s, and no host command kind names them. -/
theorem run_isolated (s₁ s₂ : State) (cs₁ cs₂ : List Command) (hp : s₁.page ≠ s₂.page) :
    ∀ x₁ ∈ (run s₁ cs₁).2, ∀ x₂ ∈ (run s₂ cs₂).2, ∀ g₁ ∈ x₁.gids, ∀ g₂ ∈ x₂.gids, g₁ ≠ g₂ := by
  intro x₁ h₁ x₂ h₂ g₁ hg₁ g₂ hg₂ heq
  have e₁ := run_names_page s₁ cs₁ x₁ h₁ g₁ hg₁
  have e₂ := run_names_page s₂ cs₂ x₂ h₂ g₂ hg₂
  subst heq
  exact hp (e₁.symm.trans e₂)

/-- Says: every readback of a run is of a buffer of the run's page. With `readBuffer_owned`
(the buffer has `MAP_READ`), `buffer_usage` (such a buffer is `MAP_READ | COPY_DST` only) and
`canvas_usage` (a page canvas has no `COPY_SRC`), a readback gives only bytes that the page
wrote or copied into its own buffer.
Does not say: anything about WebGL `readPixels`, which the prelude refuses today. -/
theorem run_reads_page (s : State) (cs : List Command) :
    ∀ g size t, HostCmd.readBuffer g size t ∈ (run s cs).2 → g.page = s.page := by
  intro g size t hm
  exact run_names_page s cs _ hm g (by simp [HostCmd.gids, HostCmd.made, HostCmd.uses])

/-! ## Deleted objects are not used -/

theorem lookup_filter_ne {α : Type} (l : List (Nat × α)) (id : Nat) :
    (l.filter (·.1 != id)).lookup id = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.filter_cons, bne_iff_ne, ne_eq]
    by_cases hk : k = id
    · simp [hk, ih]
    · simp only [hk, not_false_eq_true, if_true, List.lookup_cons]
      have : (id == k) = false := by simp; omega
      simp [this, ih]

/-- Kind: invariant of `destroy`.
Says: once a page's `destroy id` is accepted, the page's table has no object `id`. -/
theorem step_destroy_gone {s s' : State} {id : Nat} {out : List HostCmd}
    (h : step s (.destroy id) = .ok (s', out)) : s'.get id = none := by
  obtain ⟨ch, s'', hp, _, _, ha, rfl⟩ := step_ok h
  simp only [plan, bind, Except.bind, pure, Except.pure] at hp
  split at hp
  · cases hp
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, _⟩ := hp
    simp only [apply, Except.ok.injEq] at ha
    subst ha
    simp [State.get, remove, lookup_filter_ne]

/-- Kind: invariant (the WebGL rule that a deleted buffer, program or texture is not used).
Says: after a page's `destroy id` is accepted, no command that passes the final check against
the new table uses the destroyed object, until the page makes a new object with that id.
Does not say: which WebGL error the page sees for such a use (the prelude reports Lean's
refusal). -/
theorem destroyed_not_used {s s' : State} {id : Nat} {out : List HostCmd} {c : HostCmd}
    (h : step s (.destroy id) = .ok (s', out)) (hc : c.safe s' = true) :
    (⟨s.page, id⟩ : Gid) ∉ c.uses := by
  intro hm
  have ho := safe_uses_owned hc _ hm
  simp [owned, step_destroy_gone h] at ho

end L4Factoidal.PageGpu
