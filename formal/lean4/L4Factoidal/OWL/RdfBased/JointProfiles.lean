/-
OWL 2 Profiles §§2.2.1, 3.2.1 and 4.2.1, second edition.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/
Direct Semantics §2.1 and RDF-Based Semantics §4.1.

A Direct map may retain only a subset of the standard names. Here
we exhibit the subsets for the predefined names usable in each
profile. This is independent of profile recognition, the choice of
checker semantics and the datatypes an implementation supports.
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes
import L4Factoidal.OWL.ProfileConditions

namespace L4Factoidal.OWL
open L4Factoidal.RDF

namespace DS.DatatypeMap
variable {A : Type} (D : DatatypeMap A) (keep : WfIri → Prop) [DecidablePred keep]

def select : DatatypeMap A where
  names t := D.names t ∧ keep t
  space t := if keep t then D.space t else fun _ => False
  lexical t := if keep t then D.lexical t else fun _ => none
  facetSpace t := if keep t then D.facetSpace t else fun _ _ => False
  facet := D.facet
  excludesLiteral h := D.excludesLiteral h.1
  space_name := by
    intro t v h
    split at h
    · exact ⟨D.space_name h,by assumption⟩
    · contradiction
  lexical_mem := by
    intro t s v h
    split at h
    · rename_i ht
      rw [if_pos ht]
      exact D.lexical_mem h
    · contradiction
  facet_name := by
    intro t f v h
    split at h
    · exact ⟨D.facet_name h,by assumption⟩
    · contradiction

theorem select_agrees : (D.select keep).AgreesWith D := by
  intro t ht _
  refine ⟨if_pos ht.2,if_pos ht.2,if_pos ht.2,?_⟩
  intro f b _
  funext x
  simp only [facetExtension,select,if_pos ht.2]

theorem selected_value (l : WfLiteral) :
    (D.select keep).value l = if keep (literalTerm l).1 then D.value l else none := by
  by_cases h : keep (literalTerm l).1 <;> simp [select,value,h]

end DS.DatatypeMap

namespace RdfBased.JointDatatypes
open Profiles DS

def permitted (profile : Profile) (u : WfIri) : Prop :=
  match profile with
  | .el => u.val ∈ elDatatypes
  | .ql => u.val ∈ qlDatatypes
  | .rl => u.val ∈ rlDatatypes

instance (pr : Profile) : DecidablePred (permitted pr) := by
  intro u
  cases pr <;> unfold permitted <;> infer_instance

variable (o : Options) (pr : Profile)

noncomputable def selected : DatatypeMap (Domain o) :=
  (direct o).select (permitted pr)

theorem selected_iff (t : WfIri) :
    (selected o pr).names t ↔ permitted pr t ∧ t ≠ rdfsLiteral := by
  change (direct o).names t ∧ permitted pr t ↔ _
  constructor
  · rintro ⟨name,h⟩
    exact ⟨h,fun eq => (direct o).excludesLiteral (eq ▸ name)⟩
  · rintro ⟨ok,ne⟩
    have known : Predefined t := by
      apply (predefined_iff t).mpr
      cases pr
      · exact .inl ok
      · exact .inl ok
      · exact .inr ok
    exact ⟨(standard o t).mpr ((DirectMap.standard_iff t).mp (known.resolve_right ne)),ok⟩

theorem same_meaning (t : WfIri) (ht : (selected o pr).names t) :
    (DirectMap.meaning (selected o pr) t).Agrees (DirectMap.meaning (direct o) t) :=
  (DirectMap.agrees_iff _ _).mp ((direct o).select_agrees (permitted pr)) t ht ht.1

theorem el_ql : selected o .el = selected o .ql := rfl

theorem union (t : WfIri) :
    (direct o).names t ↔ (selected o .el).names t ∨ (selected o .rl).names t := by
  constructor
  · intro ht
    have known := (DirectMap.standard_iff t).mpr ((standard o t).mp ht)
    exact ((predefined_iff t).mp (.inl known)).imp (fun h => ⟨ht,h⟩) (fun h => ⟨ht,h⟩)
  · exact fun h => h.elim And.left And.left

/-- An attempt to use exactly these entries in the RDF-Based map
would omit a mandatory name. The full map remains available for
every profile, including RL. -/
theorem missing_required :
    ∃ t ∈ VocabularyTables.datatypeNames, ¬ (selected o pr).names t := by
  cases pr
  · exact ⟨xsdBoolean,by decide +kernel,fun h =>
      (by decide : ¬ permitted .el xsdBoolean) h.2⟩
  · exact ⟨xsdBoolean,by decide +kernel,fun h =>
      (by decide : ¬ permitted .ql xsdBoolean) h.2⟩
  · exact ⟨Numeric.realIRI,by decide +kernel,fun h =>
      (by decide : ¬ permitted .rl Numeric.realIRI) h.2⟩

theorem incomplete {ref : DatatypeMaps.Reference (Domain o)} {m : DatatypeMaps.Map (Domain o)}
    (exactNames : ∀ t, (∃ d, m t = some d) ↔ (selected o pr).names t) :
    ¬ DatatypeMaps.Admissible ref m := by
  obtain ⟨t,ht,absent⟩ := missing_required o pr
  intro admissible
  obtain ⟨d,h,_⟩ := admissible t ht
  exact absent ((exactNames t).mp ⟨d,h⟩)

#print axioms DatatypeMap.select_agrees
#print axioms DatatypeMap.selected_value
#print axioms selected_iff
#print axioms same_meaning
#print axioms el_ql
#print axioms union
#print axioms missing_required
#print axioms incomplete
end RdfBased.JointDatatypes
end L4Factoidal.OWL
