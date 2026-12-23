/-
OWL 2 Conformance (2012) §§2.1, 3.2.3 and 3.2.6.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

A test can have independent readings for the premise, conclusion,
non-conclusion and their normative serialisations. Resolve imports and
standardise anonymous individuals apart within each family. No union
of the families is required. The reference datatype map is common.
-/
import L4Factoidal.OWL.ProfileIdentification

namespace L4Factoidal.OWL.Profiles.Identification
open Struct

/-- The root key belongs to the family selected for its input.
Equal keys on different inputs need not denote the same ontology.
Each family carries its own resolution relation and apartness proof. -/
abbrev Selection (Id : Type) := Input Id → DL.Family Id

variable {Id V : Type} (iri : String → Prop) (pick : Selection Id)
    (standard : DS.DatatypeMap V) (p : Profile)
    (candidate : Input Id → DL.Family Id → Prop)

namespace Test
variable (t : Test Id)

def Selected : Prop :=
  ∀ d, t.Required d → d.InProfile iri (pick d) standard p

theorem selected_constant (F : DL.Family Id) :
    t.Selected iri (fun _ => F) standard p ↔ t.InProfile iri F standard p := Iff.rfl

theorem selected_out_iff :
    ¬ t.Selected iri pick standard p ↔
      ∃ d, t.Required d ∧ ¬ d.InProfile iri (pick d) standard p := by
  rw [Selected, Classical.not_forall]
  simp only [Classical.not_imp]

/-- The candidate relation specifies which families are readings of
this particular input, including the correspondence to its root.
Choosing an arbitrary family cannot establish that correspondence. -/
def AdmitsProfile : Prop :=
  ∀ d, t.Required d → ∃ F, candidate d F ∧ d.InProfile iri F standard p

/-- To refute existence one input must fail under every admissible
reading. Failure on the selected family alone has a weaker conclusion. -/
theorem no_reading_iff :
    ¬ t.AdmitsProfile iri standard p candidate ↔
      ∃ d, t.Required d ∧ ∀ F, candidate d F → ¬ d.InProfile iri F standard p := by
  rw [AdmitsProfile, Classical.not_forall]
  simp only [Classical.not_imp, not_exists, not_and]

variable {iri pick standard p candidate t} {d : Input Id}

/-- Imported sources must meet DL requirements inside this input's
own import closure. The stronger profile condition applies at its root. -/
theorem Selected.atSource (h : t.Selected iri pick standard p) (req : t.Required d)
    {i : Id} (path : Imports.Closure (pick d).edge d.root i) :
    (pick d).AtSource standard i :=
  (h d req).2.dl.sources i path

theorem Selected.scope (h : t.Selected iri pick standard p) (req : t.Required d) :
    ∀ a, (pick d).axiomSet d.root a → DS.Scope.axiom (DL.allNames standard) a :=
  (h d req).2.dl.scope

theorem Selected.admits (h : t.Selected iri pick standard p)
    (ok : ∀ d, t.Required d → candidate d (pick d)) :
    t.AdmitsProfile iri standard p candidate :=
  fun d req => ⟨pick d,ok d req,h d req⟩

/-- An alternative admissible family can repair a single failed input.
The original selection still fails on that same required input. -/
theorem alternative (req : t.Required d) (bad : ¬ d.InProfile iri (pick d) standard p)
    (others : ∀ e, t.Required e → e ≠ d →
      candidate e (pick e) ∧ e.InProfile iri (pick e) standard p)
    {other : DL.Family Id} (ok : candidate d other) (good : d.InProfile iri other standard p) :
    ¬ t.Selected iri pick standard p ∧ t.AdmitsProfile iri standard p candidate := by
  refine ⟨fun all => bad (all d req),fun e he => ?_⟩
  by_cases eq : e = d
  · subst e
    exact ⟨other,ok,good⟩
  · exact ⟨pick e,others e he eq⟩

end Test

/-- Agreement with one explicit test label on this selection. -/
def SelectedAccurate (t : Test Id) (l : Labels) (b : Bool) : Prop :=
  t.Applicable ∧ l.Expected p b ∧ (b = true ↔ t.Selected iri pick standard p)

theorem selectedAccurate_constant (F : DL.Family Id) (t : Test Id) (l : Labels) (b : Bool) :
    SelectedAccurate iri (fun _ => F) standard p t l b ↔ Accurate iri F standard p t l b :=
  Iff.rfl

#print axioms Test.selected_constant
#print axioms Test.selected_out_iff
#print axioms Test.no_reading_iff
#print axioms Test.Selected.atSource
#print axioms Test.Selected.scope
#print axioms Test.Selected.admits
#print axioms Test.alternative
#print axioms selectedAccurate_constant
end L4Factoidal.OWL.Profiles.Identification
