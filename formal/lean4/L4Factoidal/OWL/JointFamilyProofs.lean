/-
OWL 2 Structural Specification §§3–5 and 11, Profiles §§2–4,
Conformance §§2.1–2.2.1 (second edition).

Each verdict is about one selected family. The same datatype map
must work in all sources and at all positions. Positive document
membership also needs the syntax of the actual RDF/XML input.
-/
import L4Factoidal.OWL.JointFamily

namespace L4Factoidal.OWL.JointFamily
open Struct Struct.Imports Struct.DL Profiles RdfBased.JointDatatypes L4Factoidal.RDF

/-- A refusal of a sufficient test cannot disprove membership. -/
def Status.Sound (P : Prop) : Status → Prop
  | .certified => P
  | .excluded => ¬P
  | .pending => True

theorem Status.Sound.restrict {P Q : Prop} {s : Status} {b : Bool}
    (h : s.Sound P) (correct : b = true ↔ Q) : (s.restrict b).Sound (P ∧ Q) := by
  cases b with
  | false => exact fun both => Bool.false_ne_true (correct.mpr both.2)
  | true =>
    cases s with
    | certified => exact ⟨h,correct.mp rfl⟩
    | excluded => exact fun both => h both.1
    | pending => exact trivial

namespace Reading
variable {Id : Type} {x : Reading} {F : Family Id} {root : Id} {o : Options}

theorem annotation_met (law : JointFragments.Laws o) (ok : x.annotationGrammar = true) :
    JointScope.Met o x.annotations := by
  intro r hr
  have hit := List.all_eq_true.mp ok r hr
  cases r with
  | patterns => exact law.supports
  | xml text => exact XmlContentCheck.sound_in law.content hit
  | langtag | unsupported => contradiction

namespace Valid

theorem map_of_met (h : x.Valid F root)
    (logical : JointScope.Met o (JointScope.requirements x.logical))
    (annotations : JointScope.Met o x.annotations) :
    F.MapConditions root (direct o) := by
  have docs (i : Id) (path : Closure F.edge root i) :
      (∀ a, (F.doc i).annotations a → AnnotationValues (direct o) (Structural.annotationId a)) ∧
      (∀ a, (F.doc i).axioms a → AxiomAnnotations (direct o) (Structural.axiomId a)) := by
    obtain ⟨d,mem,eq⟩ := (h.docs _).mpr ⟨i,path,rfl⟩
    rw [← eq]
    exact JointAnnotationScope.sound o (fun r hr =>
      annotations r (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨d,mem,hr⟩)))
  refine ⟨?_,?_,fun i p => (docs i p).1,fun i p => (docs i p).2⟩
  · funext t
    exact propext ((standard o t).trans (RdfBased.DirectMap.standard_iff t).symm)
  · have scope := JointScope.scope o logical
    rw [StructuralCheck.InScope,h.cover] at scope
    exact fun i path a mem => scope a ⟨i,path,mem⟩

theorem dl_of_met (h : x.Valid F root) (ok : x.family.mandatory = true)
    (logical : JointScope.Met o (JointScope.requirements x.logical))
    (annotations : JointScope.Met o x.annotations) :
    F.Conditions (direct o) root :=
  (h.syntaxReport.conditions _).mpr ⟨ok,h.resolution,h.map_of_met logical annotations⟩

theorem dl_sound (h : x.Valid F root) (law : JointFragments.Laws o) :
    x.dl.Sound (F.Conditions (direct o) root) := by
  unfold dl
  split
  · rename_i bad
    intro valid
    have ok := ((h.syntaxReport.conditions _).mp valid).1
    have nonempty : JointScope.rejectedXml x.logical ≠ [] := by
      intro e
      simp [ok,e] at bad
    obtain ⟨s,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    apply JointFragments.outside law (JointScope.vocab o) mem
    rw [StructuralCheck.InScope,h.cover]
    exact valid.scope
  · rename_i allowed
    split
    · rename_i ok
      rw [Bool.and_eq_true] at ok
      have required : x.family.mandatory = true := by
        cases e : x.family.mandatory
        · simp [e] at allowed
        · rfl
      exact h.dl_of_met required (JointFragments.met law ok.1) (annotation_met law ok.2)
    · exact trivial

theorem profile_sound (h : x.Valid F root) (law : JointFragments.Laws o) (p : Profile) :
    (x.profile p).Sound (p.Conditions F (direct o) root) := by
  have eq : p.Conditions F (direct o) root =
      (F.Conditions (direct o) root ∧ p.Restrictions F root) :=
    propext ⟨fun c => ⟨c.dl,c.profile⟩,fun c => ⟨c.1,c.2⟩⟩
  rw [eq]
  exact (h.dl_sound law).restrict (h.restrictions_iff p)

variable {y : Reading}

private theorem annotation_transfer (h : x.Valid F root) (k : y.Valid F root)
    {r : JointScope.Requirement} (m : r ∈ x.annotations) : r ∈ y.annotations := by
  rw [annotations,List.mem_eraseDups,List.mem_flatMap] at m ⊢
  obtain ⟨d,mem,req⟩ := m
  obtain ⟨e,hit,same⟩ := (k.docs d.written).mpr ((h.docs _).mp ⟨d,mem,rfl⟩)
  exact ⟨e,hit,(JointAnnotationScope.requirements_congr (d := e) (e := d)
    (by rw [same]; simp) (by rw [same]; simp) r).mpr req⟩

theorem annotation_congr (h : x.Valid F root) (k : y.Valid F root)
    (r : JointScope.Requirement) : r ∈ x.annotations ↔ r ∈ y.annotations :=
  ⟨h.annotation_transfer k,k.annotation_transfer h⟩

/-- A list can repeat a source or present its axioms and annotations
in another order. Only the represented sets contribute to a verdict. -/
theorem dl_congr (h : x.Valid F root) (k : y.Valid F root) : x.dl = y.dl := by
  have same : ∀ a, a ∈ x.logical.axioms ↔ a ∈ y.logical.axioms := by
    intro a
    exact iff_of_eq (congrFun (h.cover.trans k.cover.symm) a)
  have anns : x.annotationGrammar = y.annotationGrammar := by
    apply Bool.eq_iff_iff.mpr
    simp only [annotationGrammar,List.all_eq_true,h.annotation_congr k]
  have bad : (JointScope.rejectedXml x.logical).isEmpty =
      (JointScope.rejectedXml y.logical).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,JointScope.rejected_congr same]
  rw [dl,dl,h.syntaxReport.unique k.syntaxReport,JointFragments.check_congr same,anns,bad]

theorem profile_congr (h : x.Valid F root) (k : y.Valid F root) (p : Profile) :
    x.profile p = y.profile p := by
  have same := Bool.eq_iff_iff.mpr ((h.restrictions_iff p).trans (k.restrictions_iff p).symm)
  rw [profile,profile,same,h.dl_congr k]

end Valid

variable {r : Mapping.Resolve.Retrieval} {start : WfIri}
    (out : Mapping.Resolve.Result r start) {xml : Prop}

theorem dl_document (law : JointFragments.Laws o) (syntaxOk : xml)
    (hit : (resolved out).dl = .certified) :
    ((r.source start xml).document (direct o)).inLanguage .dl := by
  have ok := (resolved_valid out).dl_sound law
  rw [hit] at ok
  exact out.dl syntaxOk ok

theorem profile_document (law : JointFragments.Laws o) (syntaxOk : xml) (p : Profile)
    (hit : (resolved out).profile p = .certified) :
    ((r.source start xml).document (direct o)).inLanguage p.language := by
  have ok := (resolved_valid out).profile_sound law p
  rw [hit] at ok
  exact out.profile p syntaxOk ok

#print axioms Valid.annotation_congr
#print axioms Valid.dl_congr
#print axioms Valid.profile_congr
#print axioms Valid.map_of_met
#print axioms Valid.dl_of_met
#print axioms Valid.dl_sound
#print axioms Valid.profile_sound
#print axioms dl_document
#print axioms profile_document
end Reading
end L4Factoidal.OWL.JointFamily
