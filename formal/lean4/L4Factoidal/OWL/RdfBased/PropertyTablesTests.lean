/-
Proof controls for OWL 2 RDF-Based Semantics Tables 5.11–5.15.
-/
import L4Factoidal.OWL.RdfBased.PropertyTables

namespace L4Factoidal.OWL.RdfBased.PropertyTablesTests
open L4Factoidal.RDF L4Factoidal.OWL.RL

-- A pair of opposite relations distinguishes order and repeated steps.
private def alternating : Interp where
  idom := Bool
  idomWit := false
  iIri _ := false
  iLit _ := true
  iTt _ _ _ := false
  iext p x y := x = p ∧ y = !p

example : PropertyPath alternating [false,true] false false :=
  ⟨true, ⟨rfl,rfl⟩, false, ⟨rfl,rfl⟩, rfl⟩

example : ¬ PropertyPath alternating [true,false] false false :=
  fun ⟨_, h, _⟩ => Bool.false_ne_true h.1

example : ¬ PropertyPath alternating [false,false] false false := by
  rintro ⟨y, first, z, second, _⟩
  exact Bool.false_ne_true (second.1.symm.trans first.2)

-- The five tables in isolation allow all names to coincide when IP,
-- IC and IODP are empty. This reduct does not assert the other tables.
private def emptyExt : Interp where
  idom := Unit
  idomWit := ()
  iIri _ := ()
  iLit _ := ()
  iTt _ _ _ := ()
  iext _ _ _ := False

private theorem empty_tables : PropertyTables emptyExt := by
  constructor <;> simp [icext, NegativeIndividual, NegativeValue, emptyExt]

example : ¬ icext emptyExt () (emptyExt.iIri owlSymmetricProperty) :=
  fun m => ((empty_tables.symmetric _).mp m).1

variable {i : Interp} (h : PropertyTables i)

-- Empty readings always apply, even if rdf:nil has additional readings.
include h in
example {p : i.idom} (ref : icext i p (i.iIri owlReflexiveProperty))
    {ps : List i.idom} (also : SeqIs i (i.iIri rdfNil) ps) :
    ∀ x y, PropertyPath i ps x y → i.iext p x y :=
  ((h.chain p _ _ also).mp ((h.emptyChain_iff p).mpr ref)).2.2

include h in
example {p : i.idom} (ref : icext i p (i.iIri owlReflexiveProperty))
    (irref : icext i p (i.iIri owlIrreflexiveProperty)) : False :=
  ((h.irreflexive p).mp irref).2 i.idomWit (((h.reflexive p).mp ref).2 i.idomWit)

include h in
example {p : i.idom} (asym : icext i p (i.iIri owlAsymmetricProperty)) :
    icext i p (i.iIri owlIrreflexiveProperty) := by
  obtain ⟨hp, no⟩ := (h.asymmetric p).mp asym
  exact (h.irreflexive p).mpr ⟨hp, fun x xx => no x x xx xx⟩

include h in
example {p q : i.idom} (inv : i.iext (i.iIri owlInverseOf) p q)
    (fn : icext i p (i.iIri owlFunctionalProperty)) :
    icext i q (i.iIri owlInverseFunctionalProperty) :=
  (h.inverse_functional_iff inv).mp fn

-- A repeated key property may use the same shared value twice.
include h in
example {c s p x y z : i.idom} (seq : SeqIs i s [p,p])
    (key : i.iext (i.iIri owlHasKey) c s) (hx : icext i x c) (hy : icext i y c)
    (xz : i.iext p x z) (yz : i.iext p y z) : x = y := by
  apply h.condHasKey c s x y [p,p] key seq hx hy
  intro q mem
  have eq : q = p := by simpa using mem
  exact eq.symm ▸ (show ∃ v, i.iext p x v ∧ i.iext p y v from ⟨z,xz,yz⟩)

include h in
example {c x y : i.idom} (key : i.iext (i.iIri owlHasKey) c (i.iIri rdfNil))
    (hx : icext i x c) (hy : icext i y c) : x = y :=
  ((h.emptyKey_iff c).mp key).2 x y hx hy

-- Reverse existential obligations and forward exclusions must agree.
include h in
example {a p b : i.idom} (hp : icext i p (i.iIri RDFS.rdfProperty)) :
    (∃ z, NegativeIndividual i z a p b) ↔ ¬ i.iext p a b :=
  ⟨fun ⟨z, hz⟩ => h.negativeIndividual z a p b hz, h.negativeIndividualWitness a p b hp⟩

include h in
example {a p v : i.idom} (hv : icext i v (i.iIri RDFS.rdfsLiteral)) :
    (∃ z, NegativeValue i z a p v) ↔
      icext i p (i.iIri owlDatatypeProperty) ∧ ¬ i.iext p a v :=
  ⟨fun ⟨z, hz⟩ => h.negativeValue z a p v hz,
    fun ⟨dp, neg⟩ => h.negativeValueWitness a p v dp hv neg⟩

#print axioms empty_tables

end L4Factoidal.OWL.RdfBased.PropertyTablesTests
