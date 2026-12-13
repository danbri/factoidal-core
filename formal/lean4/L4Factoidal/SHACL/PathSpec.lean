/-
SHACL §2.3.1, W3C Recommendation 20 July 2017.
https://www.w3.org/TR/2017/REC-shacl-20170720/#property-paths
SPARQL 1.1 Query Language §§18.4, 18.5.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#propertypaths

For a fixed focus node, a path denotes a set of reachable RDF nodes.
The meaning depends on the graph and the abstract path. Parsing and
checking the SHACL list and blank-node syntax are separate obligations.
No data graph enumeration, traversal order or recursion budget occurs here.
-/
import L4Factoidal.SHACL.InstanceSpec
import L4Factoidal.SHACL.PathSyntax

namespace L4Factoidal.SHACL.Spec
open L4Factoidal.RDF

/-- At least one application of a relation. A walk may revisit a node. -/
inductive Plus (r : Term → Term → Prop) (x : Term) : Term → Prop
  | first {y} (edge : r x y) : Plus r x y
  | step {y z} (prior : Plus r x y) (edge : r y z) : Plus r x z

mutual
  /-- Value-node membership for a property path. Inverse exchanges the
  endpoints. A zero-length walk ends at the focus node itself. -/
  def Reaches (g : GraphDen) : Path → Term → Term → Prop
    | .pred i => fun x y => Edge g x i y
    | .inverse p => fun x y => Reaches g p y x
    | .seq ps => Sequence g ps
    | .alt ps => Alternative g ps
    | .oneOrMore p => Plus (Reaches g p)
    | .zeroOrMore p => fun x y => x = y ∨ Plus (Reaches g p) x y
    | .zeroOrOne p => fun x y => x = y ∨ Reaches g p x y

  /-- Ordered relational composition. The empty suffix is identity. -/
  def Sequence (g : GraphDen) : List Path → Term → Term → Prop
    | [] => Eq
    | p :: ps => fun x y => ∃ z, Reaches g p x z ∧ Sequence g ps z y

  /-- Union of alternatives. The empty suffix is the empty relation. -/
  def Alternative (g : GraphDen) : List Path → Term → Term → Prop
    | [] => fun _ _ => False
    | p :: ps => fun x y => Reaches g p x y ∨ Alternative g ps x y
end

/-- Cardinality in SHACL §4.2. There are at least `n + 1` distinct value
nodes if a value can be selected leaving at least `n` other values. -/
def AtLeast : Nat → (Term → Prop) → Prop
  | 0, _ => True
  | n + 1, values => ∃ x, values x ∧ AtLeast n (fun y => y ≠ x ∧ values y)

theorem alternative_iff (g : GraphDen) (ps : List Path) (x y : Term) :
    Alternative g ps x y ↔ ∃ p ∈ ps, Reaches g p x y := by
  induction ps with
  | nil => simp [Alternative]
  | cons p ps ih => simp [Alternative, ih]

theorem Plus.prepend {r : Term → Term → Prop} {x y z : Term}
    (first : r x y) (rest : Plus r y z) : Plus r x z := by
  induction rest with
  | first e => exact .step (.first first) e
  | step _ e ih => exact .step ih e

theorem Plus.converse {r s : Term → Term → Prop}
    (flip : ∀ x y, r x y → s y x) {x y} (walk : Plus r x y) : Plus s y x := by
  induction walk with
  | first e => exact .first (flip _ _ e)
  | step _ e ih => exact .prepend (flip _ _ e) ih

theorem plus_flip {r s : Term → Term → Prop} (h : ∀ x y, r x y ↔ s y x) (x y : Term) :
    Plus r x y ↔ Plus s y x :=
  ⟨Plus.converse fun a b => (h a b).mp, Plus.converse fun a b => (h b a).mpr⟩

theorem sequence_append (g : GraphDen) (ps qs : List Path) (x y : Term) :
    Sequence g (ps ++ qs) x y ↔ ∃ z, Sequence g ps x z ∧ Sequence g qs z y := by
  induction ps generalizing x with
  | nil => simp [Sequence]
  | cons p ps ih =>
    simp only [List.cons_append, Sequence, ih]
    constructor
    · rintro ⟨z, hz, t, ht, h⟩
      exact ⟨t, ⟨z, hz, ht⟩, h⟩
    · rintro ⟨t, ⟨z, hz, ht⟩, h⟩
      exact ⟨z, hz, t, ht, h⟩

end L4Factoidal.SHACL.Spec
