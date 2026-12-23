/-
OWL 2 Structural Specification §3.7 and Conformance §§2.1.1, 3.2.6.
The reader can accept a repeated prefix even though every admissible
interpretation of the IRI grammar fails the declaration condition.
This check concerns occurrences in the source, before expansion.
-/
import L4Factoidal.OWL.ProfileReadings
import L4Factoidal.OWL.PrefixRefinement

namespace L4Factoidal.OWL.JointProfileHeaders
open FS.Prefix Profiles Profiles.Identification L4Factoidal.RDF

/-- Check only uniqueness and reserved names. Independent of IRI validation. -/
def names (ds : List Declaration) : Bool :=
  decide (ds.map Prod.fst).Nodup && ds.all fun d => !(standard.map Prod.fst).contains d.1

theorem names_iff (ds : List Declaration) : names ds = true ↔
    (ds.map Prod.fst).Nodup ∧ ∀ d ∈ ds, ¬ Reserved d.1 := by
  simp [names,Reserved,List.all_eq_true]

theorem required {iri : String → Prop} {ds : List Declaration} (ok : Valid iri ds) :
    names ds = true := (names_iff ds).mpr ok.2

/-- The IRI policy of the executable diagnostic is an additional choice. -/
theorem strict_iff (ds : List Declaration) : check .strict ds = true ↔
    (∀ d ∈ ds, Spelling (fun i => isAbsoluteIri i = true) d) ∧ names ds = true := by
  rw [check_strict_iff,names_iff]
  rfl

variable {Id V : Type} {t : Test Id} {d : Input Id} {ds : List Declaration} {grammar : Prop}
    (iri : String → Prop) (D : DS.DatatypeMap V) (p : Profile)

theorem unreadable (form : d.form = .functional ds grammar) (bad : names ds = false) :
    ¬ d.Readable iri := by
  intro h
  have valid := h.1
  rw [form] at valid
  exact Bool.false_ne_true (bad.symm.trans (required valid.1))

theorem excludes_all {candidate : Input Id → Struct.DL.Family Id → Prop}
    (req : t.Required d) (form : d.form = .functional ds grammar) (bad : names ds = false) :
    ¬ t.AdmitsProfile iri D p candidate := by
  intro accepted
  obtain ⟨_,_,ok⟩ := accepted d req
  exact unreadable iri form bad ok.1

theorem excludes_dl (pick : Selection Id)
    (req : t.Required d) (form : d.form = .functional ds grammar) (bad : names ds = false) :
    ¬ ∀ e, t.Required e → e.InDL iri (pick e) D := by
  intro accepted
  exact unreadable iri form bad (accepted d req).1

#print axioms names_iff
#print axioms strict_iff
#print axioms unreadable
#print axioms excludes_all
#print axioms excludes_dl
end L4Factoidal.OWL.JointProfileHeaders
