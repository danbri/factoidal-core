/-
Tables 5.8–5.15 for the interpretation with nonempty lists.
The last cell has an AllDifferent and an AllDisjointClasses witness.
It has no AllDisjointProperties witness since its entry is not a property.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListTables

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

private theorem group (s : U M) :
    (∃ z, icext J z (cls 4) ∧ (J).iext ((J).iIri owlMembers) z s) ↔
      s = nil ∨ s = cls 14 := by
  constructor
  · rintro ⟨z,_,edge⟩
    exact ((members lit _ _).mp edge).imp And.right And.right
  · rintro (rfl | rfl)
    · exact ⟨prop 24,universal lit _,(members lit _ _).mpr (.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨cls 4,universal lit _,(members lit _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

private theorem distinct (s : U M) (xs : List (U M)) (read : SeqIs J s xs) :
    (∃ z, icext J z (cls 4) ∧ (J).iext ((J).iIri owlMembers) z s) ↔ xs.Nodup := by
  rw [group]
  rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,last⟩
  · simp
  · rw [or_iff_right cell.ne_nil,rep.single,last]

private theorem dj {s : U M} {xs : List (U M)} (rep : Repeats (cls 4) xs)
    (last : xs = [cls 4] ↔ s = cls 14) :
    RelationTables.DisjointClasses J xs ↔ s = cls 14 :=
  (rep.disjoint (typed lit)).trans ((or_iff_left (fun h => h nil (universal lit _))).trans last)

private theorem empty_classes : RelationTables.DisjointClasses J [] :=
  ⟨by simp,fun j => Fin.elim0 j⟩

private theorem relational (h : RelationTables I) : RelationTables J where
  subClassOf := h.subClassOf
  subPropertyOf := h.subPropertyOf
  domain := h.domain
  range := h.range
  sameAs := h.sameAs
  differentFrom := h.differentFrom
  equivalentClass := h.equivalentClass
  disjointWith := h.disjointWith
  equivalentProperty := h.equivalentProperty
  propertyDisjointWith := h.propertyDisjointWith
  disjointUnionOf z s xs read := by
    rw [disjointUnion]
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,last⟩
    · have ne : nil (M := M) ≠ cls 14 := by intro e; cases e
      simpa [ne,empty_classes lit] using empty lit z
    · rw [dj lit rep last,or_iff_right (fun a => cell.ne_nil a.2)]
      by_cases e : s = cls 14
      · simpa only [e,rep.some,universal lit,iff_true,true_and,and_true] using full lit z
      · simp [e]
  allDifferent := distinct lit
  distinctMembers := distinct lit
  allDisjointClasses s xs read := by
    refine (group lit s).trans ?_
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,last⟩
    · exact iff_of_true (.inl rfl) (empty_classes lit)
    · rw [or_iff_right cell.ne_nil,dj lit rep last]
  allDisjointProperties s xs read := by
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,_⟩
    · exact iff_of_true ⟨prop 24,isProperty lit 24,(members lit _ _).mpr (.inl ⟨rfl,rfl⟩)⟩
        ⟨by simp,fun j => Fin.elim0 j⟩
    · apply iff_of_false _ (fun h => notProperty lit (h.1 _ rep.member))
      rintro ⟨z,hz,edge⟩
      rcases (members lit _ _).mp edge with ⟨_,e⟩ | ⟨rfl,_⟩
      · exact cell.ne_nil e
      · exact notProperty lit hz

theorem relations : RelationTables J := relational lit (Expanded.relations lit)

private theorem propertyLaws (h : PropertyTables I) : PropertyTables J where
  chain q s ps read := by
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,_⟩
    · exact h.chain q nil [] rfl
    · change (I).iext (prop 18) q s ↔ _
      rw [prop_edge,chain_link]
      exact iff_of_false (fun e => cell.ne_nil e.2) (fun a => notProperty lit (a.2.1 _ rep.member))
  inverse := h.inverse
  functional := h.functional
  inverseFunctional := h.inverseFunctional
  reflexive := h.reflexive
  irreflexive := h.irreflexive
  symmetric := h.symmetric
  asymmetric := h.asymmetric
  transitive := h.transitive
  hasKey c s ps read := by
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,_⟩
    · exact h.hasKey c nil [] rfl
    · change (I).iext (prop 19) c s ↔ _
      rw [prop_edge,key_link]
      exact iff_of_false (fun e => cell.ne_nil e.2) (fun a => notProperty lit (a.2.1 _ rep.member))
  negativeIndividual := h.negativeIndividual
  negativeIndividualWitness := h.negativeIndividualWitness
  negativeValue := h.negativeValue
  negativeValueWitness := h.negativeValueWitness

theorem properties : PropertyTables J := propertyLaws lit (property_tables lit)

#print axioms relations
#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
