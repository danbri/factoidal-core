/-
OWL 2 RDF-Based Semantics, second edition, §§4–5, Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Semantic_Conditions_for_Property_Restrictions

Each premise entails an equality of extensions. Multiple values of
owl:onProperty give simultaneous constraints on the same class. No
assumption about the shape of an RDF document or a unique list reading
enters these conditions.
-/
import L4Factoidal.OWL.RdfBased.VocabularyTables
import L4Factoidal.OWL.DirectSpec

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF RL

/-- The INNI part of the datatype interpretation. An embedding gives
numerical values independently of their lexical spellings. The rest of
the datatype map and the interpretation of literals must be supplied
separately. -/
structure NonnegativeValues (i : RDF.Interp) where
  value : Nat → i.idom
  distinct : ∀ {m n}, value m = value n → m = n
  extension : ∀ v, icext i v (i.iIri xsdNonNegativeInteger) ↔ ∃ n, value n = v

namespace RestrictionTables

inductive Bound where
  | minimum | maximum | exactly

def Bound.predicate : Bound → WfIri
  | .minimum => owlMinCardinality
  | .maximum => owlMaxCardinality
  | .exactly => owlCardinality

def Bound.qualified : Bound → WfIri
  | .minimum => owlMinQualifiedCardinality
  | .maximum => owlMaxQualifiedCardinality
  | .exactly => owlQualifiedCardinality

/-- Only the mathematical injection predicate is shared with the Direct
Semantics. The carrier here is IR. No finiteness hypothesis is needed. -/
def Bound.holds {α : Type} (b : Bound) (n : Nat) (P : α → Prop) : Prop :=
  match b with
  | .minimum => Direct.AtLeast n P
  | .maximum => ¬ Direct.AtLeast (n+1) P
  | .exactly => Direct.AtLeast n P ∧ ¬ Direct.AtLeast (n+1) P

/-- A tuple is indexed by sequence position. Repeated properties
may supply different values at different positions. -/
def Fills (i : RDF.Interp) (ps : List i.idom) (x : i.idom)
    (ys : Fin ps.length → i.idom) : Prop :=
  ∀ j, i.iext (ps.get j) x (ys j)

/-- The optional extension in §§5.3 and 5.6 must agree with ordinary
class extensions on unary tuples. The Recommendation does not supply
a built-in interpretation of higher arities. -/
structure TupleExtension (i : RDF.Interp) where
  member : i.idom → (n : Nat) → (Fin n → i.idom) → Prop
  unary : ∀ c ys, member c 1 ys ↔ icext i (ys 0) c

/-- Both additional rows require a nonempty sequence. The typing
conclusion is part of each row. -/
structure OnProperties (i : RDF.Interp) (t : TupleExtension i) : Prop where
  someValues : ∀ z c s ps, SeqIs i s ps → ps ≠ [] →
    i.iext (i.iIri owlSomeValuesFrom) z c → i.iext (i.iIri VocabularyTables.owlOnProperties) z s →
    (∀ p ∈ ps, icext i p (i.iIri RDFS.rdfProperty)) ∧
      ∀ x, icext i x z ↔ ∃ ys, Fills i ps x ys ∧ t.member c ps.length ys
  allValues : ∀ z c s ps, SeqIs i s ps → ps ≠ [] →
    i.iext (i.iIri owlAllValuesFrom) z c → i.iext (i.iIri VocabularyTables.owlOnProperties) z s →
    (∀ p ∈ ps, icext i p (i.iIri RDFS.rdfProperty)) ∧
      ∀ x, icext i x z ↔ ∀ ys, Fills i ps x ys → t.member c ps.length ys

end RestrictionTables

open RestrictionTables

/-- Mandatory rows of Table 5.6. Even the self condition is triggered
by any object of owl:hasSelf. Table 5.3 allows the whole
resource domain as its range. -/
structure RestrictionTables (i : RDF.Interp) (nn : NonnegativeValues i) : Prop where
  someValues : ∀ z c p, i.iext (i.iIri owlSomeValuesFrom) z c →
    i.iext (i.iIri owlOnProperty) z p →
    ∀ x, icext i x z ↔ ∃ y, i.iext p x y ∧ icext i y c
  allValues : ∀ z c p, i.iext (i.iIri owlAllValuesFrom) z c →
    i.iext (i.iIri owlOnProperty) z p →
    ∀ x, icext i x z ↔ ∀ y, i.iext p x y → icext i y c
  hasValue : ∀ z a p, i.iext (i.iIri owlHasValue) z a →
    i.iext (i.iIri owlOnProperty) z p →
    ∀ x, icext i x z ↔ i.iext p x a
  hasSelf : ∀ z v p, i.iext (i.iIri owlHasSelf) z v →
    i.iext (i.iIri owlOnProperty) z p →
    ∀ x, icext i x z ↔ i.iext p x x
  cardinality : ∀ (b : Bound) z n p, i.iext (i.iIri b.predicate) z (nn.value n) →
    i.iext (i.iIri owlOnProperty) z p →
    ∀ x, icext i x z ↔ b.holds n (i.iext p x)
  onClass : ∀ (b : Bound) z n p c, i.iext (i.iIri b.qualified) z (nn.value n) →
    i.iext (i.iIri owlOnProperty) z p → i.iext (i.iIri owlOnClass) z c →
    ∀ x, icext i x z ↔ b.holds n (fun y => i.iext p x y ∧ icext i y c)
  onData : ∀ (b : Bound) z n p d, i.iext (i.iIri b.qualified) z (nn.value n) →
    i.iext (i.iIri owlOnProperty) z p → i.iext (i.iIri VocabularyTables.owlOnDataRange) z d →
    icext i p (i.iIri owlDatatypeProperty) ∧
    ∀ x, icext i x z ↔ b.holds n (fun y =>
      icext i y (i.iIri RDFS.rdfsLiteral) ∧ i.iext p x y ∧ icext i y d)

namespace RestrictionTables
variable {i : RDF.Interp} {nn : NonnegativeValues i} (h : RestrictionTables i nn)

include h in
theorem value_condition : CondHasValue i := fun z p a x hp ha => h.hasValue z a p ha hp x

include h in
theorem universal_condition : CondAllValuesFrom i :=
  fun z p c x y hp hc hx => (h.allValues z c p hc hp x).mp hx y

include h in
/-- A single RDF restriction can mention two properties. A fixed
value on it makes the two inverse images coincide. No structural
conversion to a single OWL 2 DL expression is presumed. -/
theorem common_value {z p q a : i.idom} (hp : i.iext (i.iIri owlOnProperty) z p)
    (hq : i.iext (i.iIri owlOnProperty) z q) (ha : i.iext (i.iIri owlHasValue) z a)
    (x : i.idom) : i.iext p x a ↔ i.iext q x a :=
  (h.hasValue z a p ha hp x).symm.trans (h.hasValue z a q ha hq x)

theorem minimum_one {α : Type} (P : α → Prop) : Bound.minimum.holds 1 P ↔ ∃ y, P y := by
  constructor
  · rintro ⟨f,_,hit⟩
    exact ⟨f 0,hit 0⟩
  · rintro ⟨y,hy⟩
    exact ⟨fun _ => y, fun _ _ _ => Subsingleton.elim _ _, fun _ => hy⟩

theorem exactly_zero {α : Type} (P : α → Prop) : Bound.exactly.holds 0 P ↔ ¬ ∃ y, P y :=
  (and_iff_right (show Direct.AtLeast 0 P from
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩)).trans (not_congr (minimum_one P))

#print axioms value_condition
#print axioms universal_condition
#print axioms common_value
#print axioms exactly_zero
end RestrictionTables
end L4Factoidal.OWL.RdfBased
