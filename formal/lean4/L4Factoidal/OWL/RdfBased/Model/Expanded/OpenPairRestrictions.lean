/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.6 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

In this interpretation owl:onProperty has just one pair. Its source
denotes the whole domain and its target relates every pair of resources.
An owl:allValuesFrom edge out of the source therefore requires the
target class to contain every resource as well.
-/
import L4Factoidal.OWL.RdfBased.MinimumLaws
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
open L4Factoidal.RDF

/-- Verification.
Says: all mandatory restriction rows hold for this interpretation
with any embedding of the nonnegative integers.
Does not say: owl:allValuesFrom generally denotes class equivalence. -/
theorem restrictions {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
    (mode : n.layout = .minimum) (ns : NonnegativeValues (interp n lit)) :
    RestrictionTables (interp n lit) ns where
  someValues _ _ _ e _ := (no_link lit _ _ e).elim
  allValues z c p e onP x := by
    have src := ((MaximumRole.link n z p).mp onP).1
    rw [mode] at src
    subst z
    have full := (MinimumRole.vocabulary n lit false).classes.thing.2
    have eq := (((MaximumRole.relations n lit).equivalentClass _ _).mp e).2.2
    exact iff_of_true (full x) (fun y _ => (eq y).mp (full y))
  hasValue _ _ _ e _ := (no_link lit _ _ e).elim
  hasSelf _ _ _ e _ := (no_link lit _ _ e).elim
  cardinality kind z k p e onP x := by
    cases kind with
    | maximum | exactly => exact (no_link lit _ _ e).elim
    | minimum =>
      have hit := (MaximumRole.link n z p).mp onP
      rw [mode] at hit
      obtain ⟨rfl,rfl⟩ := hit
      have h := MinimumRole.vocabulary n lit false
      exact iff_of_true (h.classes.thing.2 x)
        (MinimumLaws.universal ns h.properties.topObjectProperty.2 x k)
  onClass _ _ _ _ _ _ _ e := (no_link lit _ _ e).elim
  onData _ _ _ _ _ _ _ e := (no_link lit _ _ e).elim

#print axioms restrictions
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
