/-
OWL 2 RDF-Based Semantics (2012), Tables 5.8 to 5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Every pair is checked, including properties with empty extensions
and resources that denote neither properties nor classes. The
restriction link and the changed property disjointness relation
are part of a concrete witness.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedClassGroups
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedDomain

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF RL

variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp n lit

/-- Model equation.
Says: the property typing condition refers to the same set of resources.
Does not say: the property extensions are unchanged. -/
theorem isProperty (x : U M) : classify x (cls 1) ↔ member 1 x :=
  (unchanged (by rw [tag_cls]; decide)).trans (type_cls 1 x)

/-- Witness verification.
Says: for the three unchanged comparison relations, checking the law
on property representatives suffices for the whole resource domain.
Does not say: property disjointness uses the same comparison pairs. -/
theorem compareProperties (p : Pred) (hp : p = 3 ∨ p = 5 ∨ p = 9)
    (test : U M → U M → Prop)
    (law : ∀ q r, edge (M := M) p (property q) (property r) ↔ test (property q) (property r))
    (x y : U M) : (J).iext (prop p) x y ↔
      icext J x ((J).iIri RDFS.rdfProperty) ∧ icext J y ((J).iIri RDFS.rdfProperty) ∧ test x y := by
  have fixed : (J).iext (prop p) x y ↔ (I).iext (prop p) x y := by
    rcases hp with rfl | rfl | rfl <;> exact Iff.rfl
  have ok : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9 := by
    rcases hp with rfl | rfl | rfl <;> decide
  exact fixed.trans ((pp_pair lit p ok test law x y).trans
    (and_congr (keepType n lit x (c := cls 1) (by rw [tag_cls]; decide))
      (and_congr (keepType n lit y (c := cls 1) (by rw [tag_cls]; decide)) Iff.rfl)))

/-- Witness verification.
Says: the modified property disjointness relation gives exactly the
disjoint pairs of property extensions.
Does not say: two resources with no edges must both be properties. -/
theorem propertyDisjoint (x y : U M) :
    (J).iext ((J).iIri owlPropertyDisjointWith) x y ↔
      icext J x ((J).iIri RDFS.rdfProperty) ∧ icext J y ((J).iIri RDFS.rdfProperty) ∧
      ∀ a b, (J).iext x a b → (J).iext y a b → False := by
  change extension n (prop 7) x y ↔ classify x (cls 1) ∧ classify y (cls 1) ∧ _
  rw [isProperty,isProperty]
  constructor
  · intro hit
    have test : below disjointMask (rows (cc 1).val) = true ∧
        below disjointMask (cols (cc 1).val) = true := by decide +kernel
    have hx : member 1 x := (rows_iff 1 _ _).mp (below_at test.1 _ hit)
    have hy : member 1 y := (cols_iff 1 _ _).mp (below_at test.2 _ hit)
    obtain ⟨p,rfl⟩ := (member_ip _).mp hx
    obtain ⟨q,rfl⟩ := (member_ip _).mp hy
    exact ⟨hx,hy,(disjoint n p q).mp hit⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨p,rfl⟩ := (member_ip _).mp hx
    obtain ⟨q,rfl⟩ := (member_ip _).mp hy
    exact (disjoint n p q).mpr h

/-- Witness verification.
Says: the candidate satisfies every relation table row, including
the biconditionals on groups and disjoint unions.
Does not say: every collection has a unique reading in arbitrary models. -/
theorem relations : RelationTables J where
  subClassOf c d := ((prop_edge lit 4 c d).trans (subC_edge c d)).trans (subC_iff c d)
  subPropertyOf := compareProperties n lit 3 (by decide)
    (fun p q => ∀ x y, extension n p x y → extension n q x y) (inclusion n)
  domain x y := by
    change extension n (prop 1) x y ↔ classify x (cls 1) ∧ classify y (cls 0) ∧ _
    rw [isProperty,isClass]
    constructor
    · intro e
      obtain ⟨hx,hy⟩ := domainTypes n x y e
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      exact ⟨hx,hy,(domain n p y hy).mp e⟩
    · rintro ⟨hx,hy,h⟩
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      exact (domain n p y hy).mpr h
  range x y := by
    change extension n (prop 2) x y ↔ classify x (cls 1) ∧ classify y (cls 0) ∧ _
    rw [isProperty,isClass]
    constructor
    · intro e
      obtain ⟨hx,hy⟩ := rangeTypes n x y e
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      exact ⟨hx,hy,(rangeOf n p y hy).mp e⟩
    · rintro ⟨hx,hy,h⟩
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      exact (rangeOf n p y hy).mpr h
  sameAs := (ClassList.relations lit).sameAs
  differentFrom := (ClassList.relations lit).differentFrom
  equivalentClass c d := ((prop_edge lit 6 c d).trans (eqC_edge c d)).trans (eqC_iff c d)
  disjointWith c d := ((prop_edge lit 8 c d).trans (disC_edge c d)).trans (disC_iff c d)
  equivalentProperty := compareProperties n lit 5 (by decide)
    (fun p q => ∀ x y, extension n p x y ↔ extension n q x y) (equality n)
  propertyDisjointWith := propertyDisjoint n lit
  disjointUnionOf := disjointUnionOf n lit
  allDifferent := allDifferent n lit
  distinctMembers := distinctMembers n lit
  allDisjointClasses := allDisjointClasses n lit
  allDisjointProperties := allDisjointProperties n lit (propertyDisjoint n lit)

#print axioms isProperty
#print axioms compareProperties
#print axioms propertyDisjoint
#print axioms relations
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
