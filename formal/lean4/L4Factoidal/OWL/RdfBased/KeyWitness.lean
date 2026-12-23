/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4, 5.6, 5.8 and 5.14.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A key can identify the witness of an existential restriction. This
uses the domain of discourse in Table 5.14. There is no NAMED
predicate of the kind used in the Direct Semantics.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.RdfBased.SingletonProperty

namespace L4Factoidal.OWL.RdfBased.KeyWitness
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {params : Parameters i}

/-- If a subclass member has the same key value as x, x belongs
to that subclass. This also applies to an unnamed member. -/
theorem subclass (sem : SemanticTables i params) {c d p s x y w : i.idom}
    (key : i.iext (i.iIri owlHasKey) c s) (read : SeqIs i s [p])
    (sub : i.iext (i.iIri rdfsSubClassOf) d c)
    (xc : icext i x c) (yd : icext i y d) (xw : i.iext p x w) (yw : i.iext p y w) :
    x = y ∧ icext i x d := by
  have yc := ((sem.relations.subClassOf d c).mp sub).2.2 y yd
  have eq := ((SingletonProperty.key_iff sem.properties read c).mp key).2.2 x y xc yc w xw yw
  exact ⟨eq,eq.symm ▸ yd⟩

/-- The subclass link in the Functional-Style Syntax premise of
New-Feature-Keys-007 is absent from its RDF/XML premise. Here the
link is an explicit hypothesis. The witness is required
to belong to d and to have one specified value. Additional intersected
classes are permitted. A list reading is a hypothesis in both places.
The result is conditional on a common value in the interpretation. -/
theorem some_values (sem : SemanticTables i params)
    {c d p s x w u a b q r t : i.idom} {cs : List i.idom}
    (key : i.iext (i.iIri owlHasKey) c s) (read : SeqIs i s [p])
    (sub : i.iext (i.iIri rdfsSubClassOf) d c)
    (xc : icext i x c) (xw : i.iext p x w) (ua : icext i u a)
    (someEdge : i.iext (i.iIri owlSomeValuesFrom) a b)
    (onQ : i.iext (i.iIri owlOnProperty) a q)
    (meet : i.iext (i.iIri owlIntersectionOf) b t)
    (parts : SeqIs i t cs) (first : d ∈ cs) (second : r ∈ cs)
    (has : i.iext (i.iIri owlHasValue) r w)
    (onP : i.iext (i.iIri owlOnProperty) r p) :
    icext i x d ∧ i.iext q u x := by
  obtain ⟨y,uy,yb⟩ := (sem.restrictions.someValues a b q someEdge onQ u).mp ua
  have all := (((sem.boolean.intersectionOf b t cs parts).mp meet).2.2 y).mp yb
  have yw := (sem.restrictions.hasValue r w p has onP y).mp (all r second)
  have yd := all d first
  obtain ⟨eq,xd⟩ := subclass sem key read sub xc yd xw yw
  exact ⟨xd,eq.symm ▸ uy⟩

#print axioms subclass
#print axioms some_values
end L4Factoidal.OWL.RdfBased.KeyWitness
