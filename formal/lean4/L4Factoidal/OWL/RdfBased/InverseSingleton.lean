/-
OWL 2 RDF-Based Semantics (2012), Tables 5.3, 5.5, 5.6, 5.8 and 5.12.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An existential restriction to a singleton can force one resource to
have every resource as an inverse successor. The nonnegative integer
value space alone precludes any finite upper bound there. This uses
the common resource domain of the RDF-Based Semantics.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.InverseSingleton
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {u v q f c s x : i.idom} {n : Nat}
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (someC : i.iext (i.iIri owlSomeValuesFrom) u c)
    (allU : i.iext (i.iIri rdfsSubClassOf) (i.iIri owlThing) u)
    (enum : i.iext (i.iIri owlOneOf) c s)
    (read : SeqIs i s [x])
    (inv : i.iext (i.iIri owlInverseOf) q f)

include h onU someC enum read inv

/-- One reading suffices, even if the head admits other readings.
Membership in the existential restriction is precisely an edge out
of the singleton member along the inverse property. -/
theorem member_iff (y : i.idom) : icext i y u ↔ i.iext f x y := by
  rw [h.restrictions.someValues u c q someC onU,← h.properties.condInverseOf q f y x inv]
  have only := ((h.boolean.oneOf c s [x] read).mp enum).2
  simp only [only,List.mem_singleton,exists_eq_right]

include allU

theorem total (y : i.idom) : i.iext f x y :=
  (member_iff h onU someC enum read inv y).mp
    (((h.relations.subClassOf _ _).mp allU).2.2 y (h.vocabulary.classes.thing.2 y))

/-- Every nonnegative integer is a resource, including values
unmentioned in the graph. No cardinality assertion is needed. -/
theorem unbounded (k : Nat) : Direct.AtLeast k (i.iext f x) :=
  ⟨fun j => p.numbers.value j.val,fun _ _ e => Fin.ext (p.numbers.distinct e),
    fun _ => total h onU someC allU enum read inv _⟩

theorem refute (onV : i.iext (i.iIri owlOnProperty) v f)
    (maxV : i.iext (i.iIri owlMaxCardinality) v (p.numbers.value n))
    (hit : icext i x v) : False :=
  ((h.restrictions.cardinality .maximum v n f maxV onV x).mp hit)
    (unbounded h onU someC allU enum read inv (n+1))

theorem refute_exact (onV : i.iext (i.iIri owlOnProperty) v f)
    (countV : i.iext (i.iIri owlCardinality) v (p.numbers.value n))
    (hit : icext i x v) : False :=
  ((h.restrictions.cardinality .exactly v n f countV onV x).mp hit).2
    (unbounded h onU someC allU enum read inv (n+1))

#print axioms member_iff
#print axioms total
#print axioms unbounded
#print axioms refute
#print axioms refute_exact
end L4Factoidal.OWL.RdfBased.InverseSingleton
