/-
OWL 2 Structural Specification (Second Edition) §§2.4, 3.7 and Table 2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Functional-Style_Syntax

Check the names in a written Functional-Style Syntax header separately
from the grammar of the prefix stems and IRIs. Only strict mode implements
the declaration restrictions in §3.7. Tolerant mode is a reader option.
-/
import L4Factoidal.OWL.JointProfileHeaders

namespace L4Factoidal.OWL.FS.Prefix

/-- Reflection.
Says: strict mode requires fresh, distinct names, while tolerant mode
requires agreement with every binding, including Table 2.
Does not say: any name or IRI is well formed. -/
theorem namesAllowed_iff (mode : Mode) (ds : List Declaration) :
    namesAllowed mode ds = true ↔
      match mode with
      | .strict => (ds.map Prod.fst).Nodup ∧ ∀ d ∈ ds, ¬ Reserved d.1
      | .tolerant => Coherent (ds ++ standard) := by
  cases mode with
  | strict => exact JointProfileHeaders.names_iff ds
  | tolerant => simp only [namesAllowed, Coherent, decide_eq_true_eq]

/-- Factorisation.
Says: for every IRI predicate, acceptance combines spelling with exactly
the selected name policy.
Does not say: a particular predicate recognises the RFC 3987 grammar. -/
theorem accepts_iff_namesAllowed (iri : String → Prop) (mode : Mode) (ds : List Declaration) :
    Accepts iri mode ds ↔ (∀ d ∈ ds, Spelling iri d) ∧ namesAllowed mode ds = true := by
  rw [namesAllowed_iff]
  cases mode <;> rfl

/-- Necessary condition.
Says: failure of the name check excludes acceptance for every IRI predicate.
Does not say: success suffices for acceptance. -/
theorem Accepts.namesAllowed {iri : String → Prop} {mode : Mode} {ds : List Declaration}
    (ok : Accepts iri mode ds) : namesAllowed mode ds = true :=
  ((accepts_iff_namesAllowed iri mode ds).mp ok).2

/-- Uniqueness.
Says: tolerant mode checks that a bound prefix determines its namespace.
Does not say: every prefix is bound or §3.7 allows repeated declarations. -/
theorem tolerant_namesAllowed_iff (ds : List Declaration) :
    namesAllowed .tolerant ds = true ↔
      ∀ p x y, Binds ds p x → Binds ds p y → x = y := by
  rw [namesAllowed_iff]
  change Coherent (ds ++ standard) ↔ _
  unfold Coherent
  constructor
  · intro pairs p x y hx hy
    have all := List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) pairs
      (pairs.imp fun h e => (h e.symm).symm)
    exact all (List.mem_append.mpr hx) (List.mem_append.mpr hy) rfl
  · intro unique
    apply List.pairwise_of_forall_mem_list
    rintro ⟨p,x⟩ hx ⟨q,y⟩ hy eq
    change p = q at eq
    subst q
    exact unique p x y (List.mem_append.mp hx) (List.mem_append.mp hy)

/-- Occurrence sensitivity.
Says: strict mode rejects two declarations of one name in any positions,
even when their namespace strings coincide.
Does not say: the declarations disagree about expansion. -/
theorem strict_rejects_repeated (before middle after : List Declaration) (p x y : String) :
    namesAllowed .strict (before ++ (p,x) :: (middle ++ (p,y) :: after)) = false := by
  rw [← Bool.not_eq_true, namesAllowed_iff]
  intro ok
  have unique := ok.1
  rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at unique
  exact unique.2.1.1 (by simp)

#print axioms namesAllowed_iff
#print axioms accepts_iff_namesAllowed
#print axioms Accepts.namesAllowed
#print axioms tolerant_namesAllowed_iff
#print axioms strict_rejects_repeated

-- Names are case sensitive and the default prefix is a name.
#guard namesAllowed .strict [("", "urn:d:"), ("OWL", "urn:upper:")]
#guard !namesAllowed .strict [("", "urn:d:"), ("", "urn:d:")]
#guard namesAllowed .tolerant [("", "urn:d:"), ("", "urn:d:")]
#guard !namesAllowed .tolerant [("", "urn:d:"), ("k", "urn:k:"), ("", "urn:e:")]
#guard !namesAllowed .strict standard
#guard namesAllowed .tolerant standard
#guard !namesAllowed .tolerant [("owl", "urn:other:")]

-- A malformed prefix stem and a relative IRI each escape this single
-- check. The full header diagnostic rejects both.
#guard namesAllowed .strict [("a.", "urn:a:")]
#guard !check .strict [("a.", "urn:a:")]
#guard namesAllowed .tolerant [("a", "relative")]
#guard !check .tolerant [("a", "relative")]

end L4Factoidal.OWL.FS.Prefix
