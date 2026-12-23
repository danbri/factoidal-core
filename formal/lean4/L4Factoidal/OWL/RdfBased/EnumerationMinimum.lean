/-
OWL 2 RDF-Based Semantics (2012), §5, Tables 5.5 and 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Every sequence at the enumeration head has to contain the same
required successors. This constrains even sequences created by
co-denotation, without assuming functionality of rdf:first or rdf:rest.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.EnumerationMinimum
open L4Factoidal.RDF RL
variable {i : RDF.Interp} {p : Parameters i} {s : i.idom} {n : Nat}

/-- One injection works across all sequence readings. -/
def Required (i : RDF.Interp) (s : i.idom) (n : Nat) : Prop :=
  Direct.AtLeast n (fun y => ∀ xs, SeqIs i s xs → y ∈ xs)

/-- Necessity.
Says: one individual subject to both restrictions forces n distinct
members common to all readings of the enumeration.
Does not say: that head has a sequence reading in this interpretation. -/
theorem required (h : SemanticTables i p) {x q u v c : i.idom}
    (en : i.iext (i.iIri owlOneOf) c s)
    (all : i.iext (i.iIri owlAllValuesFrom) u c)
    (role : i.iext (i.iIri owlOnProperty) u q) (mem : icext i x u)
    (bound : i.iext (i.iIri owlMinCardinality) v (p.numbers.value n))
    (same : i.iext (i.iIri owlOnProperty) v q) (minimum : icext i x v) :
    Required i s n := by
  have allowed := (h.restrictions.allValues u c q all role x).mp mem
  obtain ⟨f,inj,edges⟩ := (h.restrictions.cardinality .minimum v n q bound same x).mp minimum
  refine ⟨f,inj,fun j xs read => ?_⟩
  exact (((h.boolean.oneOf c s xs read).mp en).2 (f j)).mp (allowed _ (edges j))

/-- Separation.
Says: after two equal entries a rest edge cannot reach the denotation
of rdf:nil in any interpretation requiring two distinct members.
Does not say: the two cells have no further continuations. -/
theorem not_nil (h : Required i s 2) {t y z : i.idom}
    (first : i.iext (i.iIri rdfFirst) s y) (rest : i.iext (i.iIri rdfRest) s t)
    (second : i.iext (i.iIri rdfFirst) t y) (last : i.iext (i.iIri rdfRest) t z) :
    z ≠ i.iIri rdfNil := by
  intro eq
  have seq : SeqIs i s [y,y] := ⟨t,first,rest,z,second,last,eq⟩
  obtain ⟨f,inj,mem⟩ := h
  have unique (j : Fin 2) : f j = y := by simpa using mem j _ seq
  exact (by decide : (0 : Fin 2) ≠ 1) (inj _ _ ((unique 0).trans (unique 1).symm))

#print axioms required
#print axioms not_nil
end L4Factoidal.OWL.RdfBased.EnumerationMinimum
