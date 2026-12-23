/-
OWL 2 RDF-Based Semantics (2012), Tables 5.5, 5.6, 5.9, 5.12 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Count the inverse images of a finite class under a functional property.
The counting lemmas concern predicates on an arbitrary type. Here that
type is IR, and all the premises come from the RDF-Based tables.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.DirectProductCardinality

namespace L4Factoidal.OWL.RdfBased.ProductCardinality
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {p : Parameters i}

/-- The source is exactly the set of resources with a successor in
the target. Each member of the target has exactly n predecessors.
Edges to other resources need no domain or range hypothesis. -/
def Link (i : RDF.Interp) (source target : i.idom) (n : Nat) : Prop :=
  ∃ q, (∀ x y z, i.iext q x y → i.iext q x z → y = z) ∧
    (∀ x, icext i x source ↔ ∃ y, i.iext q x y ∧ icext i y target) ∧
    (∀ y, icext i y target → Direct.Exact n (fun x => i.iext q x y))

variable {source target q f u v : i.idom} {n m : Nat}

/-- An existential restriction specifies the source class. An exact
cardinality restriction on the inverse gives the fibre size. For the
latter only the inclusion from the target into the restriction is used. -/
theorem Link.of_restrictions (h : SemanticTables i p)
    (fn : icext i q (i.iIri owlFunctionalProperty))
    (inv : i.iext (i.iIri owlInverseOf) q f)
    (src : ∀ x, icext i x source ↔ icext i x u)
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (someT : i.iext (i.iIri owlSomeValuesFrom) u target)
    (dst : ∀ y, icext i y target → icext i y v)
    (onV : i.iext (i.iIri owlOnProperty) v f)
    (count : i.iext (i.iIri owlCardinality) v (p.numbers.value n)) :
    Link i source target n := by
  refine ⟨q, fun x y z => h.properties.condFunctional q x y z fn, ?_, ?_⟩
  · intro x
    exact (src x).trans (h.restrictions.someValues u target q someT onU x)
  · intro y hy
    have eq : (fun x => i.iext q x y) = i.iext f y :=
      funext fun x => propext (h.properties.condInverseOf q f x y inv)
    rw [eq]
    exact (h.restrictions.cardinality .exactly v n f count onV y).mp (dst y hy)

theorem Link.size (h : Link i source target n)
    (s : Direct.Exact m (fun y => icext i y target)) :
    Direct.Exact (m * n) (fun x => icext i x source) := by
  obtain ⟨q,fn,src,count⟩ := h
  exact Direct.Exact.fibres (i.iext q) s fn count src

/-- Two counts of the same class, one directly over a singleton and
one through an intermediate class. One sequence reading suffices.
Neither a unique name assumption nor a finite IR is required. -/
theorem product (h : SemanticTables i p) {root rows cells s d : i.idom} {k : Nat}
    (enum : i.iext (i.iIri owlOneOf) root s) (read : SeqIs i s [d])
    (first : Link i rows root n) (second : Link i cells rows m)
    (direct : Link i cells root k) : n * m = k := by
  have only := ((h.boolean.oneOf root s [d] read).mp enum).2
  have one : Direct.Exact 1 (fun y => icext i y root) := by
    simp only [only,List.mem_singleton]
    exact .singleton _
  have a := first.size one
  have b := direct.size one
  rw [Nat.one_mul] at a b
  exact (second.size a).unique b

#print axioms Link.of_restrictions
#print axioms Link.size
#print axioms product
end L4Factoidal.OWL.RdfBased.ProductCardinality
