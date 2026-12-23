/-
OWL 2 RDF-Based Semantics Tables 5.4–5.6, 5.8–5.10. Every
hasValue application describes the empty class because the
restriction property has no edges.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRoleVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRoleDomain
import L4Factoidal.OWL.RdfBased.Model.Expanded.Relations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
open L4Factoidal.RDF RL

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

theorem restrictions (ns : NonnegativeValues J) : RestrictionTables J ns where
  someValues _ _ _ e _ := (no_link lit _ _ e).elim
  allValues _ _ _ e _ := (no_link lit _ _ e).elim
  hasValue z a p _ onP x := by
    obtain ⟨rfl,rfl⟩ := (link z p).mp onP
    exact iff_of_false ((Expanded.vocabulary lit false).classes.nothing.2 x)
      (no_link lit x a)
  hasSelf _ _ _ e _ := (no_link lit _ _ e).elim
  cardinality b _ _ _ e _ := by cases b <;> exact (no_link lit _ _ e).elim
  onClass b _ _ _ _ e := by cases b <;> exact (no_link lit _ _ e).elim
  onData b _ _ _ _ e := by cases b <;> exact (no_link lit _ _ e).elim

theorem empty : EmptySequences.Empty J := no_first lit
theorem atNil : EmptySequences.EmptyRestriction J := Expanded.atNil lit

private theorem seq {s : U M} {xs : List (U M)} (h : SeqIs J s xs) : SeqIs I s xs := by
  obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty lit) h
  exact rfl

private theorem transportBoolean (h : BooleanTables I) : BooleanTables J where
  intersectionOf z s cs read := h.intersectionOf z s cs (seq lit read)
  datatypeIntersection z s ds read := h.datatypeIntersection z s ds (seq lit read)
  unionOf z s cs read := h.unionOf z s cs (seq lit read)
  datatypeUnion z s ds read := h.datatypeUnion z s ds (seq lit read)
  complementOf := h.complementOf
  datatypeComplementOf := h.datatypeComplementOf
  oneOf z s xs read := h.oneOf z s xs (seq lit read)
  datatypeOneOf z s xs read := h.datatypeOneOf z s xs (seq lit read)

private theorem transportRelations (h : RelationTables I) : RelationTables J where
  subClassOf := h.subClassOf
  subPropertyOf := pp_pair lit 3 (by decide)
    (fun p q => ∀ x y, extension p x y → extension q x y) inclusion
  domain := pc_pair lit 1 (by decide)
    (fun p c => ∀ x y, extension p x y → icext I x c)
    (by intro p c h; simp only [icext_iff]; exact domain p c h)
  range x y := by
    change extension (prop 2) x y ↔ icext I x (cls 1) ∧ icext I y (cls 0) ∧ _
    rw [classOf,classOf]
    constructor
    · intro e
      obtain ⟨hx,hy⟩ := rangeTypes x y e
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      have hit : Rel rangeMask (tag (property (M := M) p)) (tag y) := e
      rw [tag_property] at hit
      exact ⟨hx,hy,fun a b ab => (icext_iff lit b _).mpr ((rangeOf p y hy).mp hit a b ab)⟩
    · rintro ⟨hx,hy,r⟩
      obtain ⟨p,rfl⟩ := (member_ip _).mp hx
      change Rel rangeMask (tag (property (M := M) p)) (tag y)
      rw [tag_property]
      exact (rangeOf p y hy).mpr (fun a b ab => (icext_iff lit b _).mp (r a b ab))
  sameAs := h.sameAs
  differentFrom := h.differentFrom
  equivalentClass := h.equivalentClass
  disjointWith := h.disjointWith
  equivalentProperty := pp_pair lit 5 (by decide)
    (fun p q => ∀ x y, extension p x y ↔ extension q x y) equality
  propertyDisjointWith := pp_pair lit 7 (by decide)
    (fun p q => ∀ x y, extension p x y → extension q x y → False) disjoint
  disjointUnionOf z s cs read := h.disjointUnionOf z s cs (seq lit read)
  allDifferent s xs read := h.allDifferent s xs (seq lit read)
  distinctMembers s xs read := h.distinctMembers s xs (seq lit read)
  allDisjointClasses s xs read := h.allDisjointClasses s xs (seq lit read)
  allDisjointProperties s xs read := by
    obtain ⟨rfl,rfl⟩ := EmptySequences.only_nil (empty lit) read
    exact iff_of_true ((h.allDisjointProperties _ [] rfl).mpr ⟨by simp,fun k => Fin.elim0 k⟩)
      ⟨by simp,fun k => Fin.elim0 k⟩

theorem boolean : BooleanTables J := transportBoolean lit (Expanded.boolean lit)
theorem relations : RelationTables J := transportRelations lit (Expanded.relations lit)

#print axioms restrictions
#print axioms boolean
#print axioms relations
end L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
