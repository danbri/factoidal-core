/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5 and Tables
5.4, 5.6 and 5.9. Table 8.2 is an additional informative hypothesis.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A qualified maximum of one can exclude a filler from a class.
The RDF assertion that the filler belongs to a complement also
asks for a resource representing that class expression.
-/
import L4Factoidal.OWL.RdfBased.MaximumLaws
import L4Factoidal.OWL.RdfBased.TernaryDisjoint

namespace L4Factoidal.OWL.RdfBased.QualifiedComplement
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {p : Parameters i}

section
variable (h : SemanticTables i p) {x q c z a b : i.idom}
    (inst : icext i x z) (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxQualifiedCardinality) z (p.numbers.value 1))
    (onC : i.iext (i.iIri owlOnClass) z c)
    (left : i.iext q x a) (right : i.iext q x b) (member : icext i b c)
    (apart : i.iext (i.iIri owlDifferentFrom) a b)
include h inst onP limit onC left right member apart

/-- The difference is explicit. Two different names alone would
not force two different values in the qualified successor set. -/
theorem excludes : ¬ icext i a c := fun also =>
  (h.relations.differentFrom a b).mp apart
    ((MaximumLaws.qualified h inst onP limit onC left right also member).2 rfl)

/-- Exact remaining condition on a model, without comprehension. -/
theorem assertion_iff :
    TernaryDisjoint.Assertion i a c ↔ ∃ u, i.iext (i.iIri owlComplementOf) u c :=
  (TernaryDisjoint.assertion_iff h).trans
    (and_iff_right (excludes h inst onP limit onC left right member apart))
end

#print axioms excludes
#print axioms assertion_iff
end L4Factoidal.OWL.RdfBased.QualifiedComplement
