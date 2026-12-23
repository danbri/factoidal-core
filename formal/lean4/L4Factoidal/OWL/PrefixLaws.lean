/-
OWL 2 Structural Specification (Second Edition), §§2.4, 3.7, Table 2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Functional-Style_Syntax

An extra declaration can preserve expansion even when its presence
violates the syntax. These results concern the binding relation alone.
-/
import L4Factoidal.OWL.PrefixSpec

namespace L4Factoidal.OWL.FS.Prefix

variable {iri : String → Prop} {ds : List Declaration} {d : Declaration}

/-- Syntax exclusion.
Says: Even an identical reserved binding fails §3.7.
Does not say: The binding changes expansion. -/
theorem invalid_reserved (occurs : d ∈ ds) (reserved : Reserved d.1) :
    ¬ Valid iri ds :=
  fun valid => valid.2.2 d occurs reserved

/-- Uniqueness.
Says: Coherence with Table 2 determines the entire reserved declaration.
Does not say: A coherent header satisfies §3.7. -/
theorem standard_of_reserved (ok : Coherent (ds ++ standard))
    (occurs : d ∈ ds) (reserved : Reserved d.1) : d ∈ standard := by
  obtain ⟨⟨p, ns⟩, h, eq⟩ := List.mem_map.mp reserved
  have same := (List.pairwise_append.mp ok).2.2 d occurs (p, ns) h eq.symm
  exact (Prod.ext eq same.symm : (p, ns) = d) ▸ h

variable (before after : List Declaration)

/-- Invariance.
Says: Removing an explicit Table 2 binding anywhere preserves the binding
relation.
Does not say: The original header was coherent. -/
theorem binds_drop_standard (implicitBinding : d ∈ standard) :
    Binds (before ++ d :: after) = Binds (before ++ after) := by
  funext p ns
  apply propext
  simp only [Binds, List.mem_append, List.mem_cons]
  constructor
  · rintro ((hp | eq | ht) | hs)
    · exact .inl (.inl hp)
    · exact .inr (eq.symm ▸ implicitBinding)
    · exact .inl (.inr ht)
    · exact .inr hs
  · rintro ((hp | ht) | hs)
    · exact .inl (.inl hp)
    · exact .inl (.inr (.inr ht))
    · exact .inr hs

/-- Invariance.
Says: Removing a Table 2 binding preserves all abbreviated IRI expansions.
Does not say: All resulting IRIs are valid. -/
theorem expands_drop_standard (implicitBinding : d ∈ standard) :
    Expands iri (before ++ d :: after) = Expands iri (before ++ after) := by
  funext name rest full
  unfold Expands
  rw [binds_drop_standard before after implicitBinding]

#print axioms invalid_reserved
#print axioms standard_of_reserved
#print axioms binds_drop_standard
#print axioms expands_drop_standard
end L4Factoidal.OWL.FS.Prefix
