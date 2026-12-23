/-
OWL 2 Conformance, second edition, §§2.1–2.2.1.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Use a selected RDF/XML reading as a witness. A failed check here
excludes only that reading. The specification quantifies over all
mappings and is independent of this finite client.
-/
import L4Factoidal.OWL.FamilySyntaxCheck
import L4Factoidal.OWL.MappingResolveConformance

namespace L4Factoidal.OWL.Mapping.Resolve.Result
open L4Factoidal.RDF Struct Profiles Conformance

variable {V : Type} {r : Retrieval} {start : WfIri}
    (out : Result r start) (standard : DS.DatatypeMap V) {xml : Prop}

theorem profile_conditions_iff (p : Profile) :
    p.Conditions out.family standard out.root ↔
      out.syntaxReport.mandatory = true ∧ out.family.MapConditions out.root standard ∧
        p.Restrictions out.family out.root := by
  constructor
  · intro h
    obtain ⟨ok,map⟩ := (out.conditions_iff standard).mp h.dl
    exact ⟨ok,map,h.profile⟩
  · rintro ⟨ok,map,profile⟩
    exact ⟨(out.conditions_iff standard).mpr ⟨ok,map⟩,profile⟩

theorem excludes_selected (failed : out.syntaxReport.mandatory = false) :
    ¬out.family.Conditions standard out.root ∧
      ∀ p : Profile, ¬p.Conditions out.family standard out.root := by
  have bad : ¬out.family.Conditions standard out.root := by
    simp [out.conditions_iff standard,failed]
  exact ⟨bad,fun _ h => bad h.dl⟩

theorem checked_dl (syntaxOk : xml) (ok : out.syntaxReport.mandatory = true)
    (map : out.family.MapConditions out.root standard) :
    ((r.source start xml).document standard).inLanguage .dl :=
  out.dl syntaxOk ((out.conditions_iff standard).mpr ⟨ok,map⟩)

theorem checked_profile (p : Profile) (syntaxOk : xml) (ok : out.syntaxReport.mandatory = true)
    (map : out.family.MapConditions out.root standard)
    (extra : p.Restrictions out.family out.root) :
    ((r.source start xml).document standard).inLanguage p.language :=
  out.profile p syntaxOk ((out.profile_conditions_iff standard p).mpr ⟨ok,map,extra⟩)

/-- For an RL checker using Direct Semantics the input need only
belong to DL. This does not establish RL language membership. -/
theorem checked_rl_direct (syntaxOk : xml) (ok : out.syntaxReport.mandatory = true)
    (map : out.family.MapConditions out.root standard) :
    Checker.rl.accepts .direct ((r.source start xml).document standard) :=
  ((r.source start xml).rl_direct_iff standard).mpr (out.checked_dl standard syntaxOk ok map)

#print axioms profile_conditions_iff
#print axioms excludes_selected
#print axioms checked_dl
#print axioms checked_profile
#print axioms checked_rl_direct
end L4Factoidal.OWL.Mapping.Resolve.Result
