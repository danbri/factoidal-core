/-
OWL 2 Conformance (2012) §§3.1.1.1 and 3.2.3–7.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

A profile identification question covers every required input of a test.
The client keeps a row for a missing reading. Each judgement is about
the designated roots of one family under one joint datatype map.
-/
import L4Factoidal.OWL.JointFamilyProofs
import L4Factoidal.OWL.ProfileIdentification

namespace L4Factoidal.OWL.JointIdentification
open JointFamily Profiles Profiles.Identification RdfBased.JointDatatypes

/-- A missing reading prevents certification. A counterexample on one
required input suffices even if another reading is missing. An empty
table supplies no evidence that the test applies. -/
def aggregate (rows : List (Option Status)) : Status :=
  if some .excluded ∈ rows then .excluded
  else if rows ≠ [] ∧ rows.all (· == some .certified) then .certified
  else .pending

section
variable {xs ys : List (Option Status)}

theorem excluded_iff : aggregate xs = .excluded ↔ some .excluded ∈ xs := by
  unfold aggregate
  split
  · simp [*]
  · split <;> simp [*]

theorem certified_iff : aggregate xs = .certified ↔
    xs ≠ [] ∧ ∀ s ∈ xs, s = some .certified := by
  unfold aggregate
  split
  · rename_i hit
    refine ⟨by simp, fun ok => ?_⟩
    cases ok.2 _ hit
  · simp [List.all_eq_true]

theorem pending_iff : aggregate xs = .pending ↔
    some .excluded ∉ xs ∧ (xs = [] ∨ none ∈ xs ∨ some .pending ∈ xs) := by
  constructor
  · intro h
    have no : some .excluded ∉ xs := fun e => by
      rw [excluded_iff.mpr e] at h
      contradiction
    refine ⟨no, Classical.byContradiction fun bad => ?_⟩
    have ok : aggregate xs = .certified := by
      refine certified_iff.mpr ⟨fun e => bad (.inl e),?_⟩
      rintro (_ | (_ | _ | _)) mem
      · exact (bad (.inr (.inl mem))).elim
      · rfl
      · exact (no mem).elim
      · exact (bad (.inr (.inr mem))).elim
    rw [ok] at h
    contradiction
  · rintro ⟨no,h⟩
    cases e : aggregate xs with
    | excluded => exact (no (excluded_iff.mp e)).elim
    | certified =>
      obtain ⟨ne,all⟩ := certified_iff.mp e
      rcases h with empty | missing | pending
      · contradiction
      · cases all _ missing
      · cases all _ pending
    | pending => rfl

/-- Neither order nor multiplicity affects the judgement. -/
theorem aggregate_congr (same : ∀ s, s ∈ xs ↔ s ∈ ys) : aggregate xs = aggregate ys := by
  have empty : xs = [] ↔ ys = [] := by simp only [List.eq_nil_iff_forall_not_mem, same]
  cases e : aggregate xs with
  | excluded => exact (excluded_iff.mpr ((same _).mp (excluded_iff.mp e))).symm
  | certified =>
    rw [eq_comm,certified_iff]
    simpa only [ne_eq,empty,same] using certified_iff.mp e
  | pending =>
    rw [eq_comm,pending_iff]
    simpa only [empty,same] using pending_iff.mp e

theorem aggregate_perm (h : xs.Perm ys) : aggregate xs = aggregate ys :=
  aggregate_congr fun _ => h.mem_iff

theorem aggregate_eraseDups : aggregate xs.eraseDups = aggregate xs :=
  aggregate_congr fun _ => List.mem_eraseDups

end

variable {Id : Type}

abbrev Rows (Id : Type) := List (Input Id × Option Reading)

/-- Missing witnesses remain visible at the level of required inputs.
Repeated rows are allowed, even when only one is readable by the client. -/
def Covers (rows : Rows Id) (t : Test Id) : Prop :=
  ∀ d, t.Required d ↔ ∃ x, (d,x) ∈ rows

def Valid (rows : Rows Id) (F : Struct.DL.Family Id) : Prop :=
  ∀ d x, (d,some x) ∈ rows → x.Valid F d.root

def identify (rows : Rows Id) (p : Profile) : Status :=
  aggregate (rows.map fun entry => entry.2.map fun x => x.profile p)

variable {rows : Rows Id} {t : Test Id} {F : Struct.DL.Family Id}
    {p : Profile} {o : Options} {iri : String → Prop} {l : Labels}

theorem identify_excluded_iff : identify rows p = .excluded ↔
    ∃ d x, (d,some x) ∈ rows ∧ x.profile p = .excluded := by
  rw [identify, excluded_iff, List.mem_map]
  constructor
  · rintro ⟨⟨d,_ | x⟩,mem,h⟩
    · contradiction
    · exact ⟨d,x,mem,Option.some.inj h⟩
  · rintro ⟨d,x,mem,h⟩
    exact ⟨(d,some x),mem,congrArg some h⟩

theorem identify_certified_iff : identify rows p = .certified ↔
    rows ≠ [] ∧ ∀ d r, (d,r) ∈ rows → ∃ x, r = some x ∧ x.profile p = .certified := by
  rw [identify,certified_iff]
  simp only [ne_eq,List.map_eq_nil_iff,List.forall_mem_map,Prod.forall,Option.map_eq_some_iff]

theorem identify_congr {other : Rows Id} (same : ∀ r, r ∈ rows ↔ r ∈ other) :
    identify rows p = identify other p := by
  apply aggregate_congr
  intro s
  simp only [List.mem_map,same]

/-- A single required row refutes the test on the chosen family.
This direction requires neither complete coverage nor readability. -/
theorem refute {d : Input Id} {x : Reading} (law : JointFragments.Laws o)
    (required : t.Required d) (valid : x.Valid F d.root) (bad : x.profile p = .excluded) :
    ¬ t.InProfile iri F (direct o) p := by
  have out := valid.profile_sound law p
  rw [bad] at out
  exact fun h => out (h d required).2

theorem excluded (law : JointFragments.Laws o) (cover : Covers rows t) (valid : Valid rows F)
    (bad : identify rows p = .excluded) :
    t.Applicable ∧ ¬ t.InProfile iri F (direct o) p := by
  obtain ⟨d,x,mem,h⟩ := identify_excluded_iff.mp bad
  have req := (cover d).mpr ⟨some x,mem⟩
  exact ⟨⟨d,req⟩,refute law req (valid d x mem) h⟩

theorem certified (law : JointFragments.Laws o) (cover : Covers rows t) (valid : Valid rows F)
    (readable : ∀ d, t.Required d → d.Readable iri)
    (good : identify rows p = .certified) :
    t.Applicable ∧ t.InProfile iri F (direct o) p := by
  obtain ⟨ne,all⟩ := identify_certified_iff.mp good
  obtain ⟨⟨d,r⟩,mem⟩ := List.exists_mem_of_ne_nil _ ne
  refine ⟨⟨d,(cover d).mpr ⟨r,mem⟩⟩,fun a req => ⟨readable a req,?_⟩⟩
  obtain ⟨opt,hit⟩ := (cover a).mp req
  obtain ⟨x,rfl,ok⟩ := all a opt hit
  have sound := (valid a x hit).profile_sound law p
  rw [ok] at sound
  exact sound

/-- Readability is an additional premise only when issuing a positive result. -/
theorem sound (law : JointFragments.Laws o) (cover : Covers rows t) (valid : Valid rows F)
    (readable : identify rows p = .certified → ∀ d, t.Required d → d.Readable iri) :
    (identify rows p).Sound (t.InProfile iri F (direct o) p) := by
  cases e : identify rows p with
  | certified => exact (certified law cover valid (readable e) e).2
  | excluded => exact (excluded law cover valid e).2
  | pending => exact trivial

theorem accurate_positive (law : JointFragments.Laws o) (cover : Covers rows t)
    (valid : Valid rows F) (readable : ∀ d, t.Required d → d.Readable iri)
    (good : identify rows p = .certified) (label : l.Expected p true) :
    Accurate iri F (direct o) p t l true := by
  obtain ⟨app,ok⟩ := certified law cover valid readable good
  exact ⟨app,label,fun _ => ok,fun _ => rfl⟩

theorem accurate_negative (law : JointFragments.Laws o) (cover : Covers rows t)
    (valid : Valid rows F) (bad : identify rows p = .excluded) (label : l.Expected p false) :
    Accurate iri F (direct o) p t l false := by
  obtain ⟨app,no⟩ := excluded (iri := iri) law cover valid bad
  exact ⟨app,label,by simp [no]⟩

#print axioms excluded_iff
#print axioms certified_iff
#print axioms pending_iff
#print axioms aggregate_congr
#print axioms aggregate_perm
#print axioms aggregate_eraseDups
#print axioms identify_excluded_iff
#print axioms identify_certified_iff
#print axioms identify_congr
#print axioms refute
#print axioms excluded
#print axioms certified
#print axioms sound
#print axioms accurate_positive
#print axioms accurate_negative

end L4Factoidal.OWL.JointIdentification
