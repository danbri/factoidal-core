/-
OWL 2 RDF-Based Semantics (2012), Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The only owl:onProperty pair links owl:Thing to owl:topObjectProperty.
Every finite lower bound is then realized by distinct nonnegative
integer values. Qualified restrictions have no defining triples here.
-/
import L4Factoidal.OWL.RdfBased.MinimumLaws
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
open L4Factoidal.RDF

theorem restrictions {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
    (mode : n.universal = true) (ns : NonnegativeValues (interp n lit)) :
    RestrictionTables (interp n lit) ns where
  someValues _ _ _ e _ := (no_link lit _ _ e).elim
  allValues _ _ _ e _ := (no_link lit _ _ e).elim
  hasValue _ _ _ e _ := (no_link lit _ _ e).elim
  hasSelf _ _ _ e _ := (no_link lit _ _ e).elim
  cardinality kind z k p e onP x := by
    cases kind with
    | maximum | exactly => exact (no_link lit _ _ e).elim
    | minimum =>
      have hit := (MaximumRole.link n z p).mp onP
      rw [mode] at hit
      obtain ⟨rfl,rfl⟩ := hit
      have h := vocabulary n lit false
      exact iff_of_true (h.classes.thing.2 x)
        (MinimumLaws.universal ns h.properties.topObjectProperty.2 x k)
  onClass _ _ _ _ _ _ _ e := (no_link lit _ _ e).elim
  onData _ _ _ _ _ _ _ e := (no_link lit _ _ e).elim

#print axioms restrictions
end L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
