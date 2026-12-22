/-
OWL 2 RDF-Based Semantics, second edition, §§4.4–4.5 and Tables 5.11–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The parts IP, IC, IODP and LV are the class extensions specified by
Table 4.1. Variables range over IR. Section 5 admits every reading of
an RDF sequence head, including the empty reading of I(rdf:nil).
These are conditions on the shared interpretation reduct. The other
tables and datatype-map requirements remain separate.
-/
import L4Factoidal.OWL.RdfBased.Conditions

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF L4Factoidal.OWL.RL

/-- Table 5.11. An ordered sequence of properties relates the endpoints
of a path. For zero steps y₀ and yₙ are the same variable. No resource
denoting the composite property is required. -/
def PropertyPath (i : Interp) : List i.idom → i.idom → i.idom → Prop
  | [], x, y => x = y
  | p :: ps, x, y => ∃ z, i.iext p x z ∧ PropertyPath i ps z y

theorem PropertyPath.append (i : Interp) (ps qs : List i.idom) (x y : i.idom) :
    PropertyPath i (ps ++ qs) x y ↔ ∃ z, PropertyPath i ps x z ∧ PropertyPath i qs z y := by
  induction ps generalizing x with
  | nil => simp [PropertyPath]
  | cons p ps ih =>
    simp only [List.cons_append, PropertyPath, ih]
    constructor
    · rintro ⟨u, hu, z, h₁, h₂⟩
      exact ⟨z, ⟨u,hu,h₁⟩, h₂⟩
    · rintro ⟨z, ⟨u,hu,h₁⟩, h₂⟩
      exact ⟨u, hu, z, h₁, h₂⟩

theorem PropertyPath.two (i : Interp) (p q x y : i.idom) :
    PropertyPath i [p,q] x y ↔ ∃ z, i.iext p x z ∧ i.iext q z y := by
  simp [PropertyPath]

/-- Table 5.14. Each position has a shared value. All class members
and values in IR participate, with no restriction to named resources. -/
def KeyCondition (i : Interp) (c : i.idom) (ps : List i.idom) : Prop :=
  ∀ (x y : i.idom) (z : Fin ps.length → i.idom), icext i x c → icext i y c →
    (∀ k, i.iext (ps.get k) x (z k) ∧ i.iext (ps.get k) y (z k)) → x = y

/-- An equivalent quantifier order. Repeated positions are harmless
because the values for different positions may coincide. -/
theorem keyCondition_iff (i : Interp) (c : i.idom) (ps : List i.idom) :
    KeyCondition i c ps ↔ ∀ x y, icext i x c → icext i y c →
      (∀ p ∈ ps, ∃ z, i.iext p x z ∧ i.iext p y z) → x = y := by
  constructor
  · intro h x y hx hy shared
    have each (k : Fin ps.length) := shared (ps.get k) (List.get_mem ..)
    exact h x y (fun k => Classical.choose (each k)) hx hy
      (fun k => Classical.choose_spec (each k))
  · intro h x y z hx hy shared
    apply h x y hx hy
    intro p hp
    obtain ⟨k, rfl⟩ := List.get_of_mem hp
    exact ⟨z k, shared k⟩

/-- Table 5.15. The same resource z must witness all three edges. -/
def NegativeIndividual (i : Interp) (z a p b : i.idom) : Prop :=
  i.iext (i.iIri owlSourceIndividual) z a ∧
  i.iext (i.iIri owlAssertionProperty) z p ∧
  i.iext (i.iIri owlTargetIndividual) z b

def NegativeValue (i : Interp) (z a p v : i.idom) : Prop :=
  i.iext (i.iIri owlSourceIndividual) z a ∧
  i.iext (i.iIri owlAssertionProperty) z p ∧
  i.iext (i.iIri owlTargetValue) z v

structure PropertyTables (i : Interp) : Prop where
  /-- Table 5.11. -/
  chain : ∀ p s ps, SeqIs i s ps → (i.iext (i.iIri owlPropertyChainAxiom) p s ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧
    (∀ q ∈ ps, icext i q (i.iIri RDFS.rdfProperty)) ∧
    ∀ x y, PropertyPath i ps x y → i.iext p x y)
  /-- Table 5.12. -/
  inverse : ∀ p q, i.iext (i.iIri owlInverseOf) p q ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ icext i q (i.iIri RDFS.rdfProperty) ∧
    ∀ x y, i.iext p x y ↔ i.iext q y x
  /-- Table 5.13. -/
  functional : ∀ p, icext i p (i.iIri owlFunctionalProperty) ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ ∀ x y z, i.iext p x y → i.iext p x z → y = z
  inverseFunctional : ∀ p, icext i p (i.iIri owlInverseFunctionalProperty) ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ ∀ x y z, i.iext p x z → i.iext p y z → x = y
  reflexive : ∀ p, icext i p (i.iIri owlReflexiveProperty) ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ ∀ x, i.iext p x x
  irreflexive : ∀ p, icext i p (i.iIri owlIrreflexiveProperty) ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ ∀ x, ¬ i.iext p x x
  symmetric : ∀ p, icext i p (i.iIri owlSymmetricProperty) ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ ∀ x y, i.iext p x y → i.iext p y x
  asymmetric : ∀ p, icext i p (i.iIri owlAsymmetricProperty) ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ ∀ x y, i.iext p x y → ¬ i.iext p y x
  transitive : ∀ p, icext i p (i.iIri owlTransitiveProperty) ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ ∀ x y z, i.iext p x y → i.iext p y z → i.iext p x z
  /-- Table 5.14. -/
  hasKey : ∀ c s ps, SeqIs i s ps → (i.iext (i.iIri owlHasKey) c s ↔
    icext i c (i.iIri RDFS.rdfsClass) ∧
    (∀ p ∈ ps, icext i p (i.iIri RDFS.rdfProperty)) ∧ KeyCondition i c ps)
  /-- Table 5.15. The four implications have different typing premises
  and consequences. None requires an extra rdf:type edge on z. -/
  negativeIndividual : ∀ z a p b, NegativeIndividual i z a p b → ¬ i.iext p a b
  negativeIndividualWitness : ∀ a p b, icext i p (i.iIri RDFS.rdfProperty) →
    ¬ i.iext p a b → ∃ z, NegativeIndividual i z a p b
  negativeValue : ∀ z a p v, NegativeValue i z a p v →
    icext i p (i.iIri owlDatatypeProperty) ∧ ¬ i.iext p a v
  negativeValueWitness : ∀ a p v, icext i p (i.iIri owlDatatypeProperty) →
    icext i v (i.iIri RDFS.rdfsLiteral) → ¬ i.iext p a v → ∃ z, NegativeValue i z a p v

namespace PropertyTables

variable {i : Interp} (h : PropertyTables i)
include h

theorem condSymmetric : CondSymmetric i :=
  fun p x y hs => ((h.symmetric p).mp hs).2 x y

theorem condTransitive : CondTransitive i :=
  fun p x y z ht => ((h.transitive p).mp ht).2 x y z

theorem condFunctional : CondFunctional i :=
  fun p x y z hf => ((h.functional p).mp hf).2 x y z

theorem condInverseOf : CondInverseOf i :=
  fun p q x y inv => ((h.inverse p q).mp inv).2.2 x y

theorem condInverseOfSymmetric : CondInverseOfSymmetric i := by
  intro p q inv
  obtain ⟨hp,hq,converse⟩ := (h.inverse p q).mp inv
  exact (h.inverse q p).mpr ⟨hq,hp,fun x y => (converse y x).symm⟩

theorem condChain2Compose : CondChain2Compose i := by
  intro q s p r x y z ax seq left right
  exact ((h.chain q s [p,r] seq).mp ax).2.2 x z ((PropertyPath.two ..).mpr ⟨y,left,right⟩)

/-- An empty chain is contained in exactly the reflexive properties. -/
theorem emptyChain_iff (p : i.idom) :
    i.iext (i.iIri owlPropertyChainAxiom) p (i.iIri rdfNil) ↔
      icext i p (i.iIri owlReflexiveProperty) := by
  rw [h.chain p _ [] (by simp [SeqIs]), h.reflexive]
  simp [PropertyPath]

theorem selfChain_iff {p s : i.idom} (seq : SeqIs i s [p,p]) :
    i.iext (i.iIri owlPropertyChainAxiom) p s ↔ icext i p (i.iIri owlTransitiveProperty) := by
  rw [h.chain p s _ seq, h.transitive]
  constructor
  · rintro ⟨hp, _, closed⟩
    exact ⟨hp, fun x y z xy yz => closed x z ((PropertyPath.two ..).mpr ⟨y,xy,yz⟩)⟩
  · rintro ⟨hp, tr⟩
    refine ⟨hp, by simp [hp], ?_⟩
    intro x y path
    obtain ⟨z,xz,zy⟩ := (PropertyPath.two ..).mp path
    exact tr x z y xz zy

theorem condChain2Transitive : CondChain2Transitive i :=
  fun _ _ ax seq => (h.selfChain_iff seq).mp ax

theorem condHasKey : CondHasKey i :=
  fun c s _ _ ps ax seq => (keyCondition_iff i c ps).mp ((h.hasKey c s ps seq).mp ax).2.2 _ _

/-- A key with no properties compares every pair of members. -/
theorem emptyKey_iff (c : i.idom) :
    i.iext (i.iIri owlHasKey) c (i.iIri rdfNil) ↔
      icext i c (i.iIri RDFS.rdfsClass) ∧ ∀ x y, icext i x c → icext i y c → x = y := by
  rw [h.hasKey c _ [] (by simp [SeqIs]), keyCondition_iff]
  simp

theorem inverse_functional_iff {p q : i.idom} (inv : i.iext (i.iIri owlInverseOf) p q) :
    icext i p (i.iIri owlFunctionalProperty) ↔ icext i q (i.iIri owlInverseFunctionalProperty) := by
  obtain ⟨hp,hq,converse⟩ := (h.inverse p q).mp inv
  rw [h.functional, h.inverseFunctional]
  constructor
  · rintro ⟨_, f⟩
    exact ⟨hq, fun x y z l r => f z x y ((converse z x).mpr l) ((converse z y).mpr r)⟩
  · rintro ⟨_, f⟩
    exact ⟨hp, fun x y z l r => f y z x ((converse x y).mp l) ((converse x z).mp r)⟩

#print axioms condSymmetric
#print axioms condTransitive
#print axioms condFunctional
#print axioms condInverseOf
#print axioms condInverseOfSymmetric
#print axioms condChain2Compose
#print axioms emptyChain_iff
#print axioms selfChain_iff
#print axioms condChain2Transitive
#print axioms condHasKey
#print axioms emptyKey_iff
#print axioms inverse_functional_iff

end PropertyTables
end L4Factoidal.OWL.RdfBased
