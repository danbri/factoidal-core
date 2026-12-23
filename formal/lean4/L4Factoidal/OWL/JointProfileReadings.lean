/-
OWL 2 Conformance (2012) §3.2.6. Apply the profile aggregation
judgement to independent input families with one joint datatype map.
A selected reading may witness document membership. A failure about
that reading alone cannot rule out alternative document mappings.
-/
import L4Factoidal.OWL.ProfileReadings
import L4Factoidal.OWL.JointIdentification

namespace L4Factoidal.OWL.JointProfileReadings
open JointFamily JointIdentification Profiles Profiles.Identification RdfBased.JointDatatypes
open Struct Struct.DL Struct.Imports Struct.Structural L4Factoidal.RDF

variable {Id : Type}

/-- Use an arbitrary root key for a standalone ontology. This allows
standalone and resolved readings to use the same key type without
sharing a resolution table or anonymous individual scope. -/
def single [DecidableEq Id] (root : Id) (doc : Ontology) : Family Id where
  doc i := if i = root then doc.written else ({} : Ontology).written
  resolve _ := none
  apart := by
    intro i j a b _ ha hb _ _
    split at ha <;> split at hb <;> simp [Ontology.written] at ha hb <;> grind

/-- The standalone adapter already used by the client gives the same
result for any choice of the root key. Nonempty imports are refused. -/
theorem standalone_valid [DecidableEq Id] (root : Id) {doc : Ontology} {x : Reading}
    (hit : Reading.standalone doc = some x) : x.Valid (single root doc) root := by
  obtain ⟨s,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  have empty := (FamilySyntaxCheck.standalone_spec h).1
  have only : ∀ i, Closure (single root doc).edge root i → i = root := by
    apply least (S := fun i => i = root) rfl
    rintro _ _ _ ⟨_,_,e⟩
    contradiction
  have reach : ∀ i, i ∈ [root] ↔ Closure (single root doc).edge root i := by
    intro i
    rw [List.mem_singleton]
    exact ⟨fun eq => eq ▸ .self,only i⟩
  have atRoot : (single root doc).doc root = doc.written := by simp [single]
  have source : ∀ i ∈ [root], doc.written = (single root doc).doc i := by
    simpa using atRoot.symm
  have cover : doc.written.axioms = (single root doc).axiomSet root := by
    funext a
    apply propext
    constructor
    · exact fun h => ⟨root,.self,show ((single root doc).doc root).axioms a by rwa [atRoot]⟩
    · rintro ⟨i,path,m⟩
      rwa [only i path,atRoot] at m
  refine ⟨?_,?_,cover,?_⟩
  · simp only [FamilySyntaxCheck.standalone,empty,List.isEmpty_nil,if_true,Option.some.injEq] at h
    subst s
    have ids : ∀ i ∈ [root], (ontologyId doc.written).axioms = (single root doc).identities i := by
      intro i mem
      rw [List.mem_singleton.mp mem,Family.identities,← cover]
      rfl
    have spec := FamilySyntaxCheck.review_spec (docs := fun _ => doc)
      (closures := fun _ _ => doc) reach source ids
    have u := (VersionCheck.unique_iff (docs := fun _ => doc) reach source).mpr
      (fun i j hi hj _ _ _ _ => (only i hi).trans (only j hj).symm)
    have v : VersionCheck.unique [()] (fun _ => doc) = true :=
      (VersionCheck.unique_iff (F := FamilySyntaxCheck.single doc) (root := ())
        (fun i => by cases i; exact ⟨fun _ => .self,fun _ => List.mem_cons_self⟩)
        (fun _ _ => rfl)).mpr (fun _ _ _ _ _ _ _ _ => rfl)
    simp only [FamilySyntaxCheck.review,u,v] at spec ⊢
    exact spec
  · intro i path k mem
    rw [only i path,atRoot] at mem
    simp [Ontology.written,empty] at mem
  · intro d
    constructor
    · rintro ⟨src,mem,rfl⟩
      cases List.mem_singleton.mp mem
      exact ⟨root,.self,atRoot⟩
    · rintro ⟨i,path,rfl⟩
      exact ⟨doc,List.mem_singleton_self _,by rw [only i path,atRoot]⟩

/-- The two existing reading constructors can be mixed across inputs.
Each document retains its own key, even when two keys coincide. -/
inductive Presented : WfIri → Family WfIri → Reading → Prop where
  | standalone {doc x} (root : WfIri) (hit : Reading.standalone doc = some x) :
      Presented root (single root doc) x
  | resolved {r : Mapping.Resolve.Retrieval} {start : WfIri}
      (out : Mapping.Resolve.Result r start) :
      Presented out.root out.family (Reading.resolved out)

theorem Presented.valid {root F x} (h : Presented root F x) : x.Valid F root := by
  cases h with
  | standalone root hit => exact standalone_valid root hit
  | resolved out => exact Reading.resolved_valid out

def ValidFor (rows : Rows Id) (pick : Selection Id) : Prop :=
  ∀ d x, (d,some x) ∈ rows → x.Valid (pick d) d.root

theorem validFor_presented {rows : Rows WfIri} {pick : Selection WfIri}
    (h : ∀ d x, (d,some x) ∈ rows → Presented d.root (pick d) x) : ValidFor rows pick :=
  fun d x mem => (h d x mem).valid

variable {rows : Rows Id} {t : Test Id} {pick : Selection Id} {iri : String → Prop}
    {p : Profile} {o : Options} {l : Labels}

/-- One required excluded reading determines the aggregate even with
missing siblings. No assumption about those siblings is needed. -/
theorem refute {d : Input Id} {x : Reading} (law : JointFragments.Laws o)
    (req : t.Required d) (mem : (d,some x) ∈ rows)
    (valid : x.Valid (pick d) d.root) (bad : x.profile p = .excluded) :
    identify rows p = .excluded ∧ ¬ t.Selected iri pick (direct o) p := by
  have out := valid.profile_sound law p
  rw [bad] at out
  exact ⟨identify_excluded_iff.mpr ⟨d,x,mem,bad⟩,fun h => out (h d req).2⟩

theorem excluded (law : JointFragments.Laws o) (cover : Covers rows t)
    (valid : ValidFor rows pick) (bad : identify rows p = .excluded) :
    t.Applicable ∧ ¬ t.Selected iri pick (direct o) p := by
  obtain ⟨d,x,mem,h⟩ := identify_excluded_iff.mp bad
  have req := (cover d).mpr ⟨some x,mem⟩
  exact ⟨⟨d,req⟩,(refute law req mem (valid d x mem) h).2⟩

theorem certified (law : JointFragments.Laws o) (cover : Covers rows t)
    (valid : ValidFor rows pick) (readable : ∀ d, t.Required d → d.Readable iri)
    (good : identify rows p = .certified) :
    t.Applicable ∧ t.Selected iri pick (direct o) p := by
  obtain ⟨ne,all⟩ := identify_certified_iff.mp good
  obtain ⟨⟨d,r⟩,mem⟩ := List.exists_mem_of_ne_nil _ ne
  refine ⟨⟨d,(cover d).mpr ⟨r,mem⟩⟩,fun a req => ⟨readable a req,?_⟩⟩
  obtain ⟨opt,hit⟩ := (cover a).mp req
  obtain ⟨x,rfl,ok⟩ := all a opt hit
  have sound := (valid a x hit).profile_sound law p
  rw [ok] at sound
  exact sound

theorem sound (law : JointFragments.Laws o) (cover : Covers rows t)
    (valid : ValidFor rows pick)
    (readable : identify rows p = .certified → ∀ d, t.Required d → d.Readable iri) :
    (identify rows p).Sound (t.Selected iri pick (direct o) p) := by
  cases e : identify rows p with
  | certified => exact (certified law cover valid (readable e) e).2
  | excluded => exact (excluded law cover valid e).2
  | pending => exact trivial

theorem accurate_positive (law : JointFragments.Laws o) (cover : Covers rows t)
    (valid : ValidFor rows pick) (readable : ∀ d, t.Required d → d.Readable iri)
    (good : identify rows p = .certified) (label : l.Expected p true) :
    SelectedAccurate iri pick (direct o) p t l true := by
  obtain ⟨app,ok⟩ := certified law cover valid readable good
  exact ⟨app,label,fun _ => ok,fun _ => rfl⟩

theorem accurate_negative (law : JointFragments.Laws o) (cover : Covers rows t)
    (valid : ValidFor rows pick) (bad : identify rows p = .excluded)
    (label : l.Expected p false) : SelectedAccurate iri pick (direct o) p t l false := by
  obtain ⟨app,no⟩ := excluded (iri := iri) law cover valid bad
  exact ⟨app,label,by simp [no]⟩

#print axioms standalone_valid
#print axioms Presented.valid
#print axioms validFor_presented
#print axioms refute
#print axioms excluded
#print axioms certified
#print axioms sound
#print axioms accurate_positive
#print axioms accurate_negative

end L4Factoidal.OWL.JointProfileReadings
