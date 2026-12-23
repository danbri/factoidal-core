/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.2, 5.8, 5.10,
5.11, 5.13 and 5.14.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Consequences of a one-property reading of an RDF sequence. Other
readings of its head remain possible. The domain includes every
resource, so the key tests also apply to anonymous individuals.
-/
import L4Factoidal.OWL.RdfBased.RelationTables
import L4Factoidal.OWL.RdfBased.PropertyTables

namespace L4Factoidal.OWL.RdfBased.SingletonProperty
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {s p : i.idom}

/-- Table 5.10, semantic equivalence.
Says: a single entry satisfies property disjointness exactly when it is a property.
Does not say: two positions containing the same property are disjoint. -/
theorem disjoint_iff (i : RDF.Interp) (p : i.idom) :
    RelationTables.DisjointProperties i [p] ↔ icext i p (i.iIri RDFS.rdfProperty) :=
  ⟨fun h => h.1 _ List.mem_cons_self,fun hp =>
    ⟨by simp [hp],fun j k ne => (ne (Subsingleton.elim (α := Fin 1) j k)).elim⟩⟩

/-- Tables 5.8 and 5.11, semantic equivalence.
Says: the side conditions for the one-step chain from p into q are
exactly the conditions for p to be a subproperty of q.
Does not say: there exists an RDF list representing this chain. -/
theorem subproperty_iff (r : RelationTables i) (p q : i.idom) :
    i.iext (i.iIri rdfsSubPropertyOf) p q ↔
      icext i q (i.iIri RDFS.rdfProperty) ∧
      (∀ a ∈ [p], icext i a (i.iIri RDFS.rdfProperty)) ∧
      ∀ x y, PropertyPath i [p] x y → i.iext q x y := by
  rw [r.subPropertyOf]
  simp [PropertyPath,and_left_comm]

/-- Tables 5.8 and 5.11, semantic equivalence.
Says: a chain axiom with a one-property reading is equivalent to the
corresponding subproperty assertion.
Does not say: every list with p as its head has this reading. -/
theorem chain_iff (r : RelationTables i) (h : PropertyTables i)
    (seq : SeqIs i s [p]) (q : i.idom) :
    i.iext (i.iIri owlPropertyChainAxiom) q s ↔ i.iext (i.iIri rdfsSubPropertyOf) p q :=
  (h.chain q s _ seq).trans (subproperty_iff r p q).symm

/-- Table 5.14, sufficient condition.
Says: one inverse-functional entry forces the key equality on every class.
Does not say: the other entries are properties or the class is well typed. -/
theorem key_of_inverse_functional {ps : List i.idom} (c : i.idom)
    (mem : p ∈ ps) (unique : ∀ x y z, i.iext p x z → i.iext p y z → x = y) :
    KeyCondition i c ps := by
  apply (keyCondition_iff i c ps).mpr
  intro x y _ _ shared
  obtain ⟨z,left,right⟩ := shared p mem
  exact unique x y z left right

/-- Table 5.14, semantic equivalence.
Says: a one-property key tests inverse functionality on the members
of the class, with no naming requirement on the sources or shared value.
Does not say: all members have a value of that property. -/
theorem key_iff (h : PropertyTables i) (seq : SeqIs i s [p]) (c : i.idom) :
    i.iext (i.iIri owlHasKey) c s ↔
      icext i c (i.iIri RDFS.rdfsClass) ∧ icext i p (i.iIri RDFS.rdfProperty) ∧
      ∀ x y, icext i x c → icext i y c → ∀ z, i.iext p x z → i.iext p y z → x = y := by
  rw [h.hasKey _ _ _ seq,keyCondition_iff]
  simp

/-- Tables 5.2, 5.13 and 5.14, semantic equivalence.
Says: a single-property key for owl:Thing asserts inverse functionality.
Does not say: a key on a proper subclass asserts global inverse functionality. -/
theorem thing_key_iff (classes : VocabularyTables.Classes i) (h : PropertyTables i)
    (seq : SeqIs i s [p]) :
    i.iext (i.iIri owlHasKey) (i.iIri owlThing) s ↔
      icext i p (i.iIri owlInverseFunctionalProperty) := by
  rw [key_iff h seq,h.inverseFunctional]
  have top : icext i (i.iIri owlThing) (i.iIri RDFS.rdfsClass) := classes.thing.1
  simp [top,classes.thing.2]

#print axioms disjoint_iff
#print axioms subproperty_iff
#print axioms chain_iff
#print axioms key_of_inverse_functional
#print axioms key_iff
#print axioms thing_key_iff
end L4Factoidal.OWL.RdfBased.SingletonProperty
