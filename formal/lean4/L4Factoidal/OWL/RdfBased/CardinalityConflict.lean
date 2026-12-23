/-
OWL 2 RDF-Based Semantics (2012), Tables 5.3–5.6, 5.8–5.9 and 5.12.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Cardinality restrictions count distinct resources in an extension.
Their comparison concerns one interpretation at a time. The links
to restriction classes are hypotheses, with no requirement that an
interpretation contain a class representing every possible bound.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.DirectImplications

namespace L4Factoidal.OWL.RdfBased.CardinalityConflict
open L4Factoidal.RDF RL RestrictionTables

variable {b d : Bound} {n m : Nat}

/-- A lower bound on a subset also bounds the containing set from
below. An exact cardinality supplies either side of the comparison.
The predicates may describe different qualifications. -/
theorem incompatible {A : Type} {P Q : A → Prop}
    (lower : b = .minimum ∨ b = .exactly) (upper : d = .maximum ∨ d = .exactly)
    (sub : ∀ y, P y → Q y) (gt : m < n) (left : b.holds n P) (right : d.holds m Q) :
    False := by
  have many : Direct.AtLeast n P := by
    rcases lower with rfl | rfl
    · exact left
    · exact left.1
  have few : ¬ Direct.AtLeast (m+1) Q := by
    rcases upper with rfl | rfl
    · exact right
    · exact right.2
  exact few (many.weaken gt sub)

variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {u v q f r s x y z c e : i.idom}
include h

private theorem typed (onU : i.iext (i.iIri owlOnProperty) u q) :
    icext i u (i.iIri RDFS.rdfsClass) :=
  h.vocabulary.classes.restriction.2 _ (h.vocabulary.properties.onProperty.2 _ _ onU).1

private theorem lift_edge (sub : q = f ∨ i.iext (i.iIri rdfsSubPropertyOf) q f)
    (edge : i.iext q x y) : i.iext f x y := by
  rcases sub with rfl | sub
  · exact edge
  · exact ((h.relations.subPropertyOf q f).mp sub).2.2 x y edge

/-- The lower bound applies to a subproperty of the property
carrying the upper bound. The reverse inclusion would not suffice. -/
theorem disjoint_sub (lower : b = .minimum ∨ b = .exactly)
    (upper : d = .maximum ∨ d = .exactly)
    (sub : q = f ∨ i.iext (i.iIri rdfsSubPropertyOf) q f)
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (countU : i.iext (i.iIri b.predicate) u (p.numbers.value n))
    (onV : i.iext (i.iIri owlOnProperty) v f)
    (countV : i.iext (i.iIri d.predicate) v (p.numbers.value m))
    (gt : m < n) : i.iext (i.iIri owlDisjointWith) u v := by
  refine (h.relations.disjointWith u v).mpr ⟨typed h onU,typed h onV,?_⟩
  intro a left right
  exact incompatible lower upper (fun _ => lift_edge h sub) gt
    ((h.restrictions.cardinality b u n q countU onU a).mp left)
    ((h.restrictions.cardinality d v m f countV onV a).mp right)

theorem disjoint (lower : b = .minimum ∨ b = .exactly)
    (upper : d = .maximum ∨ d = .exactly)
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (countU : i.iext (i.iIri b.predicate) u (p.numbers.value n))
    (onV : i.iext (i.iIri owlOnProperty) v q)
    (countV : i.iext (i.iIri d.predicate) v (p.numbers.value m))
    (gt : m < n) : i.iext (i.iIri owlDisjointWith) u v :=
  disjoint_sub h lower upper (.inl rfl) onU countU onV countV gt

theorem minimum_maximum
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (minU : i.iext (i.iIri owlMinCardinality) u (p.numbers.value n))
    (onV : i.iext (i.iIri owlOnProperty) v q)
    (maxV : i.iext (i.iIri owlMaxCardinality) v (p.numbers.value m))
    (gt : m < n) : icext i x u → icext i x v → False :=
  ((h.relations.disjointWith u v).mp
    (disjoint h (.inl rfl) (.inl rfl) onU minU onV maxV gt)).2.2 x

/-- A pair of adjacent bounds also covers the full domain. -/
theorem min_max_dual
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (minU : i.iext (i.iIri owlMinCardinality) u (p.numbers.value (n+1)))
    (onV : i.iext (i.iIri owlOnProperty) v q)
    (maxV : i.iext (i.iIri owlMaxCardinality) v (p.numbers.value n)) :
    icext i x u ↔ ¬ icext i x v := by
  rw [h.restrictions.cardinality .minimum _ _ _ minU onU,
    h.restrictions.cardinality .maximum _ _ _ maxV onV]
  exact ⟨fun yes no => no yes,Classical.byContradiction⟩

theorem complement
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (minU : i.iext (i.iIri owlMinCardinality) u (p.numbers.value (n+1)))
    (onV : i.iext (i.iIri owlOnProperty) v q)
    (maxV : i.iext (i.iIri owlMaxCardinality) v (p.numbers.value n)) :
    i.iext (i.iIri owlComplementOf) u v :=
  (h.boolean.complementOf u v).mpr ⟨typed h onU,typed h onV,
    fun _ => min_max_dual h onU minU onV maxV⟩

/-- Exactly zero, unlike positive exact bounds, agrees with its
corresponding upper bound on every set of successors. -/
theorem complement_zero
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (oneU : i.iext (i.iIri owlMinCardinality) u (p.numbers.value 1))
    (onV : i.iext (i.iIri owlOnProperty) v q)
    (zeroV : i.iext (i.iIri owlCardinality) v (p.numbers.value 0)) :
    i.iext (i.iIri owlComplementOf) u v := by
  refine (h.boolean.complementOf u v).mpr ⟨typed h onU,typed h onV,?_⟩
  intro a
  rw [h.restrictions.cardinality .minimum u 1 q oneU onU,minimum_one,
    h.restrictions.cardinality .exactly v 0 q zeroV onV,exactly_zero]
  exact ⟨fun yes no => no yes,Classical.byContradiction⟩

/-- An upper bound at a single source suffices. No global
functionality of the superproperty is required. -/
theorem common_target
    (left : r = f ∨ i.iext (i.iIri rdfsSubPropertyOf) r f)
    (right : s = f ∨ i.iext (i.iIri rdfsSubPropertyOf) s f)
    (limit : ¬ Direct.AtLeast 2 (i.iext f x))
    (edge₁ : i.iext r x y) (edge₂ : i.iext s x z) : y = z :=
  Direct.AtLeast.unique limit (lift_edge h left edge₁) (lift_edge h right edge₂)

/-- Table 5.6 counts literal values for owl:onDataRange. The same
row types the property as a datatype property, so the condition
that every counted successor is a literal value follows from the
edge itself. This also permits comparison with an owl:onClass row. -/
theorem qualified
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (countU : i.iext (i.iIri b.qualified) u (p.numbers.value n))
    (qual : i.iext (i.iIri owlOnClass) u c ∨
      i.iext (i.iIri VocabularyTables.owlOnDataRange) u c) :
    icext i x u ↔ b.holds n (fun y => i.iext q x y ∧ icext i y c) := by
  rcases qual with cls | data
  · exact h.restrictions.onClass b u n q c countU onU cls x
  · obtain ⟨kind,holds⟩ := h.restrictions.onData b u n q c countU onU data
    rw [holds]
    apply Iff.of_eq
    apply congrArg (b.holds n)
    funext y
    apply propext
    exact ⟨And.right,fun hit => ⟨(h.vocabulary.parts.dataProperty _ kind).2 x y hit.1,hit⟩⟩

/-- Every qualifying successor for the lower bound must count
towards the upper bound. Both property and qualifier can widen. -/
theorem disjoint_qualified (lower : b = .minimum ∨ b = .exactly)
    (upper : d = .maximum ∨ d = .exactly)
    (sub : q = f ∨ i.iext (i.iIri rdfsSubPropertyOf) q f)
    (widen : c = e ∨ i.iext (i.iIri rdfsSubClassOf) c e)
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (countU : i.iext (i.iIri b.qualified) u (p.numbers.value n))
    (qualU : i.iext (i.iIri owlOnClass) u c ∨
      i.iext (i.iIri VocabularyTables.owlOnDataRange) u c)
    (onV : i.iext (i.iIri owlOnProperty) v f)
    (countV : i.iext (i.iIri d.qualified) v (p.numbers.value m))
    (qualV : i.iext (i.iIri owlOnClass) v e ∨
      i.iext (i.iIri VocabularyTables.owlOnDataRange) v e)
    (gt : m < n) : i.iext (i.iIri owlDisjointWith) u v := by
  refine (h.relations.disjointWith u v).mpr ⟨typed h onU,typed h onV,?_⟩
  intro a left right
  refine incompatible lower upper ?_ gt
    ((qualified h onU countU qualU).mp left) ((qualified h onV countV qualV).mp right)
  rintro z ⟨edge,hit⟩
  refine ⟨lift_edge h sub edge,?_⟩
  rcases widen with rfl | inc
  · exact hit
  · exact ((h.relations.subClassOf c e).mp inc).2.2 z hit

/-- Existential witnesses under subproperties of f must coincide
when f has at most one successor at the source. -/
theorem shared_targets
    (left : r = f ∨ i.iext (i.iIri rdfsSubPropertyOf) r f)
    (right : s = f ∨ i.iext (i.iIri rdfsSubPropertyOf) s f)
    (limit : ¬ Direct.AtLeast 2 (i.iext f x))
    (onU : i.iext (i.iIri owlOnProperty) u r)
    (someU : i.iext (i.iIri owlSomeValuesFrom) u c)
    (onV : i.iext (i.iIri owlOnProperty) v s)
    (someV : i.iext (i.iIri owlSomeValuesFrom) v e)
    (inU : icext i x u) (inV : icext i x v) :
    ∃ y, i.iext r x y ∧ i.iext s x y ∧ icext i y c ∧ icext i y e := by
  obtain ⟨a,ra,ac⟩ := (h.restrictions.someValues u c r someU onU x).mp inU
  obtain ⟨b,sb,be⟩ := (h.restrictions.someValues v e s someV onV x).mp inV
  obtain rfl := common_target h left right limit ra sb
  exact ⟨a,ra,sb,ac,be⟩

/-- A family of pairwise disjoint fillers requires one distinct
successor per position. This is an indexing of the hypotheses,
independent of any RDF list. The ordering carries no information.
No inequality of denotations is assumed from distinct names. -/
theorem disjoint_targets {cs : List i.idom}
    (someEach : ∀ a ∈ cs, ∃ u q, icext i x u ∧
      i.iext (i.iIri owlOnProperty) u q ∧ i.iext (i.iIri owlSomeValuesFrom) u a ∧
      (q = f ∨ i.iext (i.iIri rdfsSubPropertyOf) q f))
    (apart : cs.Pairwise fun a b => ∀ t, icext i t a → icext i t b → False) :
    Direct.AtLeast cs.length (i.iext f x) := by
  have witness (j : Fin cs.length) : ∃ y, i.iext f x y ∧ icext i y (cs.get j) := by
    obtain ⟨u,q,mem,onU,someU,sub⟩ := someEach _ (List.get_mem cs j)
    obtain ⟨y,edge,typed⟩ := (h.restrictions.someValues u _ q someU onU x).mp mem
    exact ⟨y,lift_edge h sub edge,typed⟩
  let value (j : Fin cs.length) := Classical.choose (witness j)
  have facts (j : Fin cs.length) : i.iext f x (value j) ∧ icext i (value j) (cs.get j) :=
    Classical.choose_spec (witness j)
  have different (j k : Fin cs.length) (lt : j.val < k.val) : value j ≠ value k := by
    intro eq
    have hit := (facts j).2
    rw [eq] at hit
    exact List.pairwise_iff_getElem.mp apart j.val k.val j.isLt k.isLt lt _ hit (facts k).2
  refine ⟨value,?_,fun j => (facts j).1⟩
  intro j k eq
  rcases Nat.lt_trichotomy j.val k.val with lt | same | gt
  · exact (different j k lt eq).elim
  · exact Fin.ext same
  · exact (different k j gt eq.symm).elim

#print axioms incompatible
#print axioms disjoint_sub
#print axioms disjoint
#print axioms minimum_maximum
#print axioms min_max_dual
#print axioms complement
#print axioms complement_zero
#print axioms common_target
#print axioms qualified
#print axioms disjoint_qualified
#print axioms shared_targets
#print axioms disjoint_targets
end L4Factoidal.OWL.RdfBased.CardinalityConflict
