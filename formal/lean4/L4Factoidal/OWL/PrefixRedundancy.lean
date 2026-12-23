import L4Factoidal.OWL.PrefixLaws
import L4Factoidal.OWL.PrefixRefinement

/-!
OWL 2 Structural Specification (Second Edition) §§2.4, 3.7 and Table 2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Functional-Style_Syntax

Section 3.7 forbids explicit declarations of the four built-in prefixes.
This reader refinement explains when omitting such a declaration preserves
bindings and expansion of abbreviated IRIs. It concerns the extracted
declarations only. It does not certify the remainder of an input document.
-/
namespace L4Factoidal.OWL.FS.Prefix

variable {iri : String → Prop} {ds : List Declaration} {d : Declaration}

variable (before after : List Declaration)

/-- Closure.
Says: The tolerant check is preserved on subsequences.
Does not say: Missing declarations cannot change expansion. -/
theorem tolerant_sublist {sub : List Declaration}
    (ok : Accepts iri .tolerant ds) (keep : sub.Sublist ds) :
    Accepts iri .tolerant sub :=
  ⟨fun x hx => ok.1 x (keep.subset hx), List.Pairwise.sublist (keep.append_right standard) ok.2⟩

/-- Reader refinement.
Says: Removing a reserved declaration in a coherent header preserves first-
match lookup, including misses.
Does not say: All other declarations satisfy §3.7. -/
theorem lookup_drop_reserved (ok : Accepts iri .tolerant (before ++ d :: after))
    (reserved : Reserved d.1) :
    lookupPfx ((before ++ d :: after) ++ defaultPrefixes) =
    lookupPfx ((before ++ after) ++ defaultPrefixes) := by
  have hd := standard_of_reserved ok.2 (List.mem_append.mpr (.inr List.mem_cons_self)) reserved
  have kept := tolerant_sublist ok ((List.sublist_cons_self d after).append_left before)
  funext p
  apply Option.ext
  intro ns
  rw [lookup_iff ok, lookup_iff kept, binds_drop_standard before after hd]

#print axioms tolerant_sublist
#print axioms lookup_drop_reserved
end L4Factoidal.OWL.FS.Prefix
