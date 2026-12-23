/-
OWL 2 RDF-Based Semantics, Tables 5.4–5.5 and 5.8–5.10.
Class extensions are fixed. Recheck both domain and range and
all comparisons involving changed property extensions.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumDomain
import L4Factoidal.OWL.RdfBased.Model.Expanded.Relations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
open L4Factoidal.RDF RL

variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp n lit

theorem empty : EmptySequences.Empty J := no_first lit
theorem atNil : EmptySequences.EmptyRestriction J := Expanded.atNil lit

private theorem seq {s : U M} {xs : List (U M)} (h : SeqIs J s xs) : SeqIs I s xs := by
  obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty n lit) h
  exact rfl

private theorem transportBoolean (h : BooleanTables I) : BooleanTables J where
  intersectionOf z s cs read := h.intersectionOf z s cs (seq n lit read)
  datatypeIntersection z s ds read := h.datatypeIntersection z s ds (seq n lit read)
  unionOf z s cs read := h.unionOf z s cs (seq n lit read)
  datatypeUnion z s ds read := h.datatypeUnion z s ds (seq n lit read)
  complementOf := h.complementOf
  datatypeComplementOf := h.datatypeComplementOf
  oneOf z s xs read := h.oneOf z s xs (seq n lit read)
  datatypeOneOf z s xs read := h.datatypeOneOf z s xs (seq n lit read)

private theorem transportRelations (h : RelationTables I) : RelationTables J where
  subClassOf := h.subClassOf
  subPropertyOf := pp_pair lit 3 (by decide)
    (fun p q => ∀ x y, extension n p x y → extension n q x y) (inclusion n)
  domain x y := by
    change extension n (prop 1) x y ↔ icext I x (cls 1) ∧ icext I y (cls 0) ∧ _
    rw [classOf,classOf]
    constructor
    · intro e
      obtain ⟨hx,hy⟩ := domainTypes n x y e
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      exact ⟨hx,hy,fun a b ab => (icext_iff lit a _).mpr ((domain n p y hy).mp e a b ab)⟩
    · rintro ⟨hx,hy,r⟩
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      exact (domain n p y hy).mpr (fun a b ab => (icext_iff lit a _).mp (r a b ab))
  range x y := by
    change extension n (prop 2) x y ↔ icext I x (cls 1) ∧ icext I y (cls 0) ∧ _
    rw [classOf,classOf]
    constructor
    · intro e
      obtain ⟨hx,hy⟩ := rangeTypes n x y e
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      exact ⟨hx,hy,fun a b ab => (icext_iff lit b _).mpr ((rangeOf n p y hy).mp e a b ab)⟩
    · rintro ⟨hx,hy,r⟩
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      exact (rangeOf n p y hy).mpr (fun a b ab => (icext_iff lit b _).mp (r a b ab))
  sameAs := h.sameAs
  differentFrom := h.differentFrom
  equivalentClass := h.equivalentClass
  disjointWith := h.disjointWith
  equivalentProperty := pp_pair lit 5 (by decide)
    (fun p q => ∀ x y, extension n p x y ↔ extension n q x y) (equality n)
  propertyDisjointWith := pp_pair lit 7 (by decide)
    (fun p q => ∀ x y, extension n p x y → extension n q x y → False) (disjoint n)
  disjointUnionOf z s cs read := h.disjointUnionOf z s cs (seq n lit read)
  allDifferent s xs read := h.allDifferent s xs (seq n lit read)
  distinctMembers s xs read := h.distinctMembers s xs (seq n lit read)
  allDisjointClasses s xs read := h.allDisjointClasses s xs (seq n lit read)
  allDisjointProperties s xs read := by
    obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty n lit) read
    exact iff_of_true ((h.allDisjointProperties _ [] rfl).mpr ⟨by simp,fun k => Fin.elim0 k⟩)
      ⟨by simp,fun k => Fin.elim0 k⟩

theorem boolean : BooleanTables J := transportBoolean n lit (Expanded.boolean lit)
theorem relations : RelationTables J := transportRelations n lit (Expanded.relations lit)

#print axioms boolean
#print axioms relations
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
