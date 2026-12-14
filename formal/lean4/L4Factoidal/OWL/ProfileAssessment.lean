/-
A finite client for OWL 2 Conformance §§3.1.1.1 and 3.2.6.
An inconclusive read of one required document cannot certify either
polarity of that document. A refutation of any other required input
suffices to refute the whole profile claim.
-/
import L4Factoidal.OWL.ProfileIdentification
import L4Factoidal.OWL.ProfileRefinement

namespace L4Factoidal.OWL.Profiles.Assessment
open Struct Struct.Imports Identification

/-- None means insufficient evidence, including an empty test. -/
def combine (results : List (Option Bool)) : Option Bool :=
  if some false ∈ results then some false
  else if !results.isEmpty && results.all (· == some true) then some true
  else none

theorem positive (rs : List (Option Bool)) :
    combine rs = some true ↔ rs ≠ [] ∧ ∀ r ∈ rs, r = some true := by
  by_cases h : some false ∈ rs
  · have no : ¬ ∀ r ∈ rs, r = some true := fun eq => by cases eq _ h
    simp [combine, h, no]
  · simp [combine, h, List.all_eq_true]

theorem negative (rs : List (Option Bool)) :
    combine rs = some false ↔ some false ∈ rs := by
  by_cases h : some false ∈ rs <;> simp [combine, h]

variable {Id V : Type} {iri : String → Prop} {F : DL.Family Id}
  {standard : DS.DatatypeMap V} {p : Profile} {t : Test Id}

def Sound (claim : Prop) (result : Option Bool) : Prop :=
  (result = some true → claim) ∧ (result = some false → ¬ claim)

/-- Entry point for a document already known to be DL. A Boolean
fragment verdict is justified when exactly the reachable sources
were enumerated, in any order and allowing repetition. -/
theorem structural {d : Input Id} {sources : List Ontology}
    (dl : d.InDL iri F standard)
    (docs : ∀ src : DL.Source, (∃ o ∈ sources, o.written = src) ↔
      ∃ j, Closure F.edge d.root j ∧ F.doc j = src) :
    Sound (d.InProfile iri F standard p)
      (some (p.check (Profile.axiomUnion sources) sources)) := by
  have eq := p.check_iff_conditions (Profile.axiomUnion_cover docs) docs dl.2
  refine ⟨fun h => ⟨dl.1, eq.mp (Option.some.inj h)⟩, ?_⟩
  intro h yes
  have bad := (Option.some.inj h).symm.trans (eq.mpr yes.2)
  cases bad

theorem outside_dl {d : Input Id} (bad : ¬ d.InDL iri F standard) :
    Sound (d.InProfile iri F standard p) (some false) :=
  ⟨fun h => (by cases h), fun _ yes => bad ⟨yes.1, yes.2.dl⟩⟩

theorem unknown (q : Prop) : Sound q none :=
  ⟨fun h => (by cases h), fun h => by cases h⟩

variable {inputs : List (Input Id)} {read : Input Id → Option Bool}

/-- The supplied enumeration must contain every normative input and
no other inputs. This premise is stronger than finding one readable
serialisation for each root. -/
theorem sound (cover : ∀ d, d ∈ inputs ↔ t.Required d)
    (evidence : ∀ d ∈ inputs, Sound (d.InProfile iri F standard p) (read d)) :
    Sound (t.InProfile iri F standard p) (combine (inputs.map read)) := by
  constructor
  · intro h d hd
    have mem := (cover d).mpr hd
    exact (evidence d mem).1 (((positive _).mp h).2 _ (List.mem_map_of_mem mem))
  · intro h yes
    obtain ⟨d, mem, no⟩ := List.mem_map.mp ((negative _).mp h)
    exact (evidence d mem).2 no (yes d ((cover d).mp mem))

theorem accurate {l : Labels} {b : Bool}
    (cover : ∀ d, d ∈ inputs ↔ t.Required d)
    (evidence : ∀ d ∈ inputs, Sound (d.InProfile iri F standard p) (read d))
    (expected : l.Expected p b) (result : combine (inputs.map read) = some b) :
    Accurate iri F standard p t l b := by
  have h := sound cover evidence
  refine ⟨?_, expected, ?_⟩
  · cases inputs with
    | nil => simp [combine] at result
    | cons d ds => exact ⟨d, (cover d).mp List.mem_cons_self⟩
  · cases b with
    | true => exact ⟨fun _ => h.1 result, fun _ => rfl⟩
    | false => exact ⟨fun eq => (by cases eq), fun yes => (h.2 result yes).elim⟩

#print axioms structural
#print axioms sound
#print axioms accurate

end L4Factoidal.OWL.Profiles.Assessment
