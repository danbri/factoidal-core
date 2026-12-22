/-
OWL 2 RDF-Based Semantics (2012), Tables 5.5, 5.6, 5.8, 5.9 and 5.12.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Suppose a property's declared range is equivalent to a maximum
cardinality restriction on its inverse. A resource outside the range
has no inverse successors, so it too satisfies the restriction.
The range therefore contains the whole resource domain, including
datatype values. This last observation depends on RDF-Based Semantics.
-/
import L4Factoidal.OWL.RdfBased.NegativeInfinity

namespace L4Factoidal.OWL.RdfBased.InverseMaximum
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
  {f g c z s d : i.idom} {n : Nat}
  (inv : i.iext (i.iIri owlInverseOf) f g)
  (range : i.iext (i.iIri rdfsRange) f c)
  (equiv : i.iext (i.iIri owlEquivalentClass) c z)
  (onProp : i.iext (i.iIri owlOnProperty) z g)
  (bound : i.iext (i.iIri owlMaxCardinality) z (p.numbers.value n))
  (enum : i.iext (i.iIri owlOneOf) c s)

include h inv range equiv onProp bound

/-- No lower bound on the number of successors is needed. -/
theorem covers (x : i.idom) : icext i x c := by
  by_cases member : icext i x c
  · exact member
  apply (((h.relations.equivalentClass c z).mp equiv).2.2 x).mpr
  apply (h.restrictions.cardinality .maximum z n g bound onProp x).mpr
  rintro ⟨a,_,ha⟩
  let k : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
  have edge := (h.properties.condInverseOf f g (a k) x inv).mpr (ha k)
  exact member (((h.relations.range f c).mp range).2.2 (a k) x edge)

include enum

/-- One finite reading suffices. Other readings of the same head,
repeated elements and co-denoting names do not affect the argument. -/
theorem refute {es : List i.idom} (seq : SeqIs i s es) : False := by
  apply h.no_finite_enumeration es
  intro x
  exact (((h.boolean.oneOf c s es seq).mp enum).2 x).mp
    (covers h inv range equiv onProp bound x)

/-- For a singleton enumeration only two distinct numeric values
are needed, independently of the infinitude argument. -/
theorem singleton (first : i.iext (i.iIri rdfFirst) s d)
    (rest : i.iext (i.iIri rdfRest) s (i.iIri rdfNil)) : False := by
  have seq : SeqIs i s [d] := ⟨_,first,rest,rfl⟩
  have all (x : i.idom) : x = d :=
    List.mem_singleton.mp ((((h.boolean.oneOf c s [d] seq).mp enum).2 x).mp
      (covers h inv range equiv onProp bound x))
  exact Nat.zero_ne_one (p.numbers.distinct
    ((all (p.numbers.value 0)).trans (all (p.numbers.value 1)).symm))

#print axioms covers
#print axioms refute
#print axioms singleton

end L4Factoidal.OWL.RdfBased.InverseMaximum
