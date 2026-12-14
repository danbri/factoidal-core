/-
OWL 2 Direct Semantics, second edition (11 December 2012), §§2.3.1–2.3.6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Tables 5–10 concern axioms over the chosen vocabulary, with arities
and typing supplied by the structural specification. Structural §2.1
distinguishes unordered operand sets from ordered property chains.
Indices j ≠ k in an operand set therefore refer to different structural
operands. Two different operands can have equal interpretations.
-/
import L4Factoidal.OWL.DirectExpressions
import L4Factoidal.OWL.StructuralEquivalence

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

namespace Interpretation
variable (I : Interpretation v Obj Data)

/-- Table 5. Intersections for all structurally distinct pairs are empty. -/
def disjoint (cs : List ClassExpr) : Prop :=
  ∀ a ∈ cs, ∀ b ∈ cs, Structural.classId a ≠ Structural.classId b →
    ∀ x, ¬ (I.expr a x ∧ I.expr b x)

/-- Table 6. Ordered relational composition. The empty suffix is the
identity relation. The syntax requires at least two properties in an
explicit chain. A single subproperty contributes one relation. -/
def chain : List ObjPropExpr → Obj → Obj → Prop
  | [], x, y => x = y
  | p :: ps, x, y => ∃ z, I.op p x z ∧ chain ps z y

@[simp] theorem chain_one (p : ObjPropExpr) (x y : Obj) :
    I.chain [p] x y ↔ I.op p x y := by
  simp [chain]

theorem chain_append (ps qs : List ObjPropExpr) (x y : Obj) :
    I.chain (ps ++ qs) x y ↔ ∃ z, I.chain ps x z ∧ I.chain qs z y := by
  induction ps generalizing x with
  | nil => simp [chain]
  | cons p ps ih =>
    simp only [List.cons_append, chain, ih]
    constructor
    · rintro ⟨m, h, z, hm, hz⟩
      exact ⟨z, ⟨m, h, hm⟩, hz⟩
    · rintro ⟨z, ⟨m, h, hm⟩, hz⟩
      exact ⟨m, h, z, hm, hz⟩

/-- Table 6, the seven object property characteristics. -/
def characteristic (ch : ObjPropChar) (p : ObjPropExpr) : Prop :=
  match ch with
  | .functional => ∀ x y z, I.op p x y → I.op p x z → y = z
  | .inverseFunctional => ∀ x y z, I.op p x z → I.op p y z → x = y
  | .reflexive => ∀ x, I.op p x x
  | .irreflexive => ∀ x, ¬ I.op p x x
  | .symmetric => ∀ x y, I.op p x y → I.op p y x
  | .asymmetric => ∀ x y, I.op p x y → ¬ I.op p y x
  | .transitive => ∀ x y z, I.op p x y → I.op p y z → I.op p x z

/-- Table 9. Each key property needs a common value. The subjects and
common object values must be in NAMED. The data values range over the
data domain. A key does not impose functionality on any property. -/
def key (c : ClassExpr) (ps : List ObjPropExpr) (ds : List WfIri) : Prop :=
  ∀ x y, I.expr c x → I.isNamed x → I.expr c y → I.isNamed y →
    (∀ p ∈ ps, ∃ z, I.op p x z ∧ I.op p y z ∧ I.isNamed z) →
    (∀ d ∈ ds, ∃ w, I.dp d x w ∧ I.dp d y w) → x = y

/-- Satisfaction in a fixed interpretation. Declarations and annotations
have no Direct Semantics truth conditions (§1). -/
def holds : Axiom → Prop
  -- Table 5
  | .subClassOf _ a b => ∀ x, I.expr a x → I.expr b x
  | .equivalentClasses _ cs => ∀ a ∈ cs, ∀ b ∈ cs, ∀ x, I.expr a x ↔ I.expr b x
  | .disjointClasses _ cs => I.disjoint cs
  | .disjointUnion _ c cs =>
    (∀ x, I.cls c x ↔ ∃ a ∈ cs, I.expr a x) ∧ I.disjoint cs
  -- Table 6
  | .subObjectPropertyOf _ sub sup =>
    ∀ x y, I.chain (Structural.subOperands sub) x y → I.op sup x y
  | .equivalentObjectProperties _ ps =>
    ∀ p ∈ ps, ∀ q ∈ ps, ∀ x y, I.op p x y ↔ I.op q x y
  | .disjointObjectProperties _ ps =>
    ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → ∀ x y, ¬ (I.op p x y ∧ I.op q x y)
  | .inverseObjectProperties _ p q => ∀ x y, I.op p x y ↔ I.op q y x
  | .objectPropertyDomain _ p c => ∀ x y, I.op p x y → I.expr c x
  | .objectPropertyRange _ p c => ∀ x y, I.op p x y → I.expr c y
  | .objectPropertyCharacteristic _ ch p => I.characteristic ch p
  -- Table 7
  | .subDataPropertyOf _ p q => ∀ x w, I.dp p x w → I.dp q x w
  | .equivalentDataProperties _ ds =>
    ∀ p ∈ ds, ∀ q ∈ ds, ∀ x w, I.dp p x w ↔ I.dp q x w
  | .disjointDataProperties _ ds =>
    ∀ p ∈ ds, ∀ q ∈ ds, p ≠ q → ∀ x w, ¬ (I.dp p x w ∧ I.dp q x w)
  | .dataPropertyDomain _ d c => ∀ x w, I.dp d x w → I.expr c x
  | .dataPropertyRange _ d r => ∀ x w, I.dp d x w → I.range r w
  | .functionalDataProperty _ d => ∀ x w u, I.dp d x w → I.dp d x u → w = u
  -- Tables 8 and 9
  | .datatypeDefinition _ t r => ∀ w, I.datatype t w ↔ I.range r w
  | .hasKey _ c ps ds => I.key c ps ds
  -- Table 10
  | .sameIndividual _ as => ∀ a ∈ as, ∀ b ∈ as, I.individual a = I.individual b
  | .differentIndividuals _ as =>
    ∀ a ∈ as, ∀ b ∈ as, a ≠ b → I.individual a ≠ I.individual b
  | .classAssertion _ c a => I.expr c (I.individual a)
  | .objectPropertyAssertion _ p a b => I.op p (I.individual a) (I.individual b)
  | .negativeObjectPropertyAssertion _ p a b => ¬ I.op p (I.individual a) (I.individual b)
  | .dataPropertyAssertion _ d a l => I.dp d (I.individual a) (I.literal l)
  | .negativeDataPropertyAssertion _ d a l => ¬ I.dp d (I.individual a) (I.literal l)
  -- §1
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => True

theorem holds_sub_single (anns : List Annotation) (p q : ObjPropExpr) :
    I.holds (.subObjectPropertyOf anns (.single p) q) ↔
    ∀ x y, I.op p x y → I.op q x y := by
  simp only [holds, Structural.subOperands, chain_one]

/-- Structural Specification §9.2.13. A repeated property in a chain
contributes a second step. In particular, transitivity is inclusion of
the two-step relation in the single-step relation. -/
theorem holds_transitive_iff (anns : List Annotation) (p : ObjPropExpr) :
    I.holds (.objectPropertyCharacteristic anns .transitive p) ↔
    I.holds (.subObjectPropertyOf anns (.chain [p, p]) p) := by
  change (∀ x y z, I.op p x y → I.op p y z → I.op p x z) ↔
    ∀ x z, I.chain [p, p] x z → I.op p x z
  constructor
  · rintro h x z ⟨y, hy, hz⟩
    exact h x y z hy ((I.chain_one p y z).mp hz)
  · intro h x y z hy hz
    exact h x z ⟨y, hy, (I.chain_one p y z).mpr hz⟩

/-- Equivalent quantifier order to Table 9, with one simultaneous
choice of all common values. The two index sets can be empty. -/
theorem holds_key_iff (anns : List Annotation) (c : ClassExpr)
    (ps : List ObjPropExpr) (ds : List WfIri) :
    I.holds (.hasKey anns c ps ds) ↔
      ∀ x y (z : {p // p ∈ ps} → Obj) (w : {d // d ∈ ds} → Data),
        I.expr c x → I.isNamed x → I.expr c y → I.isNamed y →
        (∀ p, I.op p.val x (z p) ∧ I.op p.val y (z p) ∧ I.isNamed (z p)) →
        (∀ d, I.dp d.val x (w d) ∧ I.dp d.val y (w d)) → x = y := by
  constructor
  · intro h x y z w hx nx hy ny hz hw
    exact h x y hx nx hy ny (fun p hp => ⟨z ⟨p, hp⟩, hz ⟨p, hp⟩⟩)
      (fun d hd => ⟨w ⟨d, hd⟩, hw ⟨d, hd⟩⟩)
  · intro h x y hx nx hy ny hz hw
    exact h x y (fun p => Classical.choose (hz p.val p.property))
      (fun d => Classical.choose (hw d.val d.property)) hx nx hy ny
      (fun p => Classical.choose_spec (hz p.val p.property))
      (fun d => Classical.choose_spec (hw d.val d.property))

#print axioms chain_append
#print axioms holds_transitive_iff
#print axioms holds_key_iff

end Interpretation
end L4Factoidal.OWL.DS
