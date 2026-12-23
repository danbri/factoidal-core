/-
OWL 2 RDF-Based Semantics Tables 5.8–5.15 for an interpretation
with class, property and individual lists. The three kinds of group
witness in Table 5.10 need not denote the same resource.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListTables
import L4Factoidal.OWL.RdfBased.PropertyList
import L4Factoidal.OWL.RdfBased.SingletonProperty
import L4Factoidal.OWL.RdfBased.ComplementaryClasses

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

private def Group (k : Kind) (s : U M) :=
  ∃ z, icext J z (cls k) ∧ (J).iext ((J).iIri owlMembers) z s

private theorem classGroup (s : U M) :
    Group lit 0 s ↔ s = nil ∨ s = cls 14 ∨ s = cls 15 ∨ s = cls 3 ∨ s = cls 18 ∨ s = cls 19 := by
  constructor
  · rintro ⟨z,hz,edge⟩
    rcases (members lit _ _).mp edge with ⟨rfl,_⟩ | ⟨_,h⟩ | ⟨rfl,_⟩
    · have cert : ¬ Mem (ext 0) (pp 24) := by unfold Mem; decide +kernel
      exact (cert ((classOf lit 0 _).mp hz)).elim
    · exact h
    · exact (notClassNil lit hz).elim
  · exact fun h => ⟨cls 4,typed lit,(members lit _ _).mpr (.inr (.inl ⟨rfl,h⟩))⟩

private theorem propGroup (s : U M) : Group lit 1 s ↔ s = nil ∨ s = cls 7 ∨ s = cls 17 := by
  constructor
  · rintro ⟨z,hz,edge⟩
    rcases (members lit _ _).mp edge with ⟨_,h⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact h
    · exact (notProperty lit 4 hz).elim
    · exact (notPropertyNil lit hz).elim
  · exact fun h => ⟨prop 24,isProperty lit 24,(members lit _ _).mpr (.inl ⟨rfl,h⟩)⟩

private theorem anyGroup (s : U M) :
    Group lit 4 s ↔ (s = nil ∨ s = cls 14 ∨ s = cls 15 ∨ s = cls 3 ∨ s = cls 18 ∨ s = cls 19) ∨
      (s = cls 7 ∨ s = cls 17) ∨ s = cls 2 ∨ s = cls 4 ∨ s = cls 5 ∨ s = cls 8 := by
  constructor
  · rintro ⟨z,_,edge⟩
    rcases (members lit _ _).mp edge with ⟨_,h | h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact ⟨cls 4,universal lit _,(members lit _ _).mpr (.inr (.inl ⟨rfl,h⟩))⟩
    · exact ⟨prop 24,universal lit _,(members lit _ _).mpr (.inl ⟨rfl,.inr h⟩)⟩
    · exact ⟨nil,universal lit _,(members lit _ _).mpr (.inr (.inr ⟨rfl,h⟩))⟩

private theorem distinct (s : U M) (xs : List (U M)) (read : SeqIs J s xs) :
    Group lit 4 s ↔ xs.Nodup := by
  rw [anyGroup]
  cases sequences lit read with
  | nilList => simp
  | universalCell cell rep last =>
    simp only [cell.ne_nil,cell.ne_singleton,cell.ne_head,cell.ne_tail,cell.ne_low 3 (by decide),
      cell.ne_dataKey,cell.ne_low 7 (by decide),cell.ne_low 2 (by decide),cell.ne_low 4 (by decide),
      cell.ne_low 5 (by decide),cell.ne_low 8 (by decide),false_or,or_false,rep.single,last]
  | emptyCell => simp
  | mixed => simp +decide [clsEq]
  | classTriple => simp +decide [clsEq]
  | classPair => simp +decide [clsEq]
  | dataKey => simp
  | property h rep last =>
    rw [rep.single,last]
    rcases h with rfl | rfl <;> simp +decide [clsEq,clsNotNil]
  | distinct h _ _ apart _ =>
    exact iff_of_true (.inr (.inr (.inr h))) apart
  | individual h rep last =>
    rw [rep.single,last]
    rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil]

private theorem dj {s : U M} {xs : List (U M)} (rep : Repeats (cls 4) xs)
    (last : xs = [cls 4] ↔ s = cls 14) :
    RelationTables.DisjointClasses J xs ↔ s = cls 14 :=
  (rep.disjoint (typed lit)).trans ((or_iff_left (fun h => h nil (universal lit _))).trans last)

private theorem empty_classes : RelationTables.DisjointClasses J [] :=
  ⟨by simp,fun j => Fin.elim0 j⟩

private theorem singleton_classes : RelationTables.DisjointClasses J [cls 5] :=
  (Repeats.disjoint (i := J) (c := cls 5) (xs := [cls 5]) (by intro x; simp)
    (isClass lit 5)).mpr (.inl rfl)

private theorem mixed_classes : RelationTables.DisjointClasses J [cls 4,cls 5] :=
  RelationTables.disjoint_pair (typed lit) (isClass lit 5) (fun x _ => noInstances lit x)

private theorem classesGroupIff (s : U M) (xs : List (U M)) (read : SeqIs J s xs) :
    Group lit 0 s ↔ RelationTables.DisjointClasses J xs := by
  rw [classGroup]
  cases sequences lit read with
  | nilList => exact iff_of_true (.inl rfl) (empty_classes lit)
  | universalCell cell rep last =>
    simp only [cell.ne_nil,cell.ne_singleton,cell.ne_head,cell.ne_tail,cell.ne_low 3 (by decide),
      false_or,or_false,dj lit rep last]
  | emptyCell => exact iff_of_true (.inr (.inr (.inl rfl))) (singleton_classes lit)
  | mixed => exact iff_of_true (by simp) (mixed_classes lit)
  | classTriple => exact iff_of_true (by simp) (SeparatedClasses.disjoint3 lit)
  | classPair => exact iff_of_true (by simp) (SeparatedClasses.disjoint2 lit)
  | dataKey =>
    exact iff_of_false (by simp +decide [clsEq,clsNotNil])
      (fun a => notClassData lit (a.1 _ List.mem_cons_self))
  | property h rep _ =>
    apply iff_of_false _ (fun a => notClassTop lit (a.1 _ rep.member))
    rcases h with rfl | rfl <;> simp +decide [clsEq,clsNotNil]
  | distinct h last _ _ _ =>
    apply iff_of_false _ (fun a => notClassNil lit (a.1 _ last))
    rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil]
  | individual h rep _ =>
    apply iff_of_false _ (fun a => notClassNil lit (a.1 _ rep.member))
    rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil]

private theorem propertiesGroupIff (s : U M) (xs : List (U M)) (read : SeqIs J s xs) :
    Group lit 1 s ↔ RelationTables.DisjointProperties J xs := by
  rw [propGroup]
  cases sequences lit read with
  | nilList => exact iff_of_true (.inl rfl) ⟨by simp,fun j => Fin.elim0 j⟩
  | universalCell cell rep _ =>
    exact iff_of_false (fun h => h.elim cell.ne_nil
      (fun e => e.elim (cell.ne_low 7 (by decide)) cell.ne_dataKey))
      (fun a => notProperty lit 4 (a.1 _ rep.member))
  | emptyCell =>
    exact iff_of_false (by simp +decide [clsEq,clsNotNil])
      (fun a => notProperty lit 5 (a.1 _ List.mem_cons_self))
  | mixed =>
    exact iff_of_false (by simp +decide [clsEq,clsNotNil])
      (fun a => notProperty lit 4 (a.1 _ List.mem_cons_self))
  | classTriple =>
    exact iff_of_false (by simp +decide [clsEq,clsNotNil])
      (fun a => notProperty lit 0 (a.1 _ List.mem_cons_self))
  | classPair =>
    exact iff_of_false (by simp +decide [clsEq,clsNotNil])
      (fun a => notProperty lit 1 (a.1 _ List.mem_cons_self))
  | dataKey =>
    exact iff_of_true (.inr (.inr rfl))
      ((SingletonProperty.disjoint_iff J _).mpr (isProperty lit 17))
  | property h rep last =>
    rw [PropertyList.disjoint lit rep,last]
    rcases h with rfl | rfl <;> simp +decide [clsEq,clsNotNil]
  | distinct h last _ _ _ =>
    apply iff_of_false _ (fun a => notPropertyNil lit (a.1 _ last))
    rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil]
  | individual h rep _ =>
    apply iff_of_false _ (fun a => notPropertyNil lit (a.1 _ rep.member))
    rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil]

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
    cases sequences lit read with
    | nilList =>
      simpa [Ne.symm (clsNotNil (M := M) 14),Ne.symm (clsNotNil (M := M) 3),
        Ne.symm (clsNotNil (M := M) 19),empty_classes lit] using empty lit z
    | universalCell cell rep last =>
      have skip : ¬ (z = cls 5 ∧ (s = nil ∨ s = cls 15)) :=
        fun a => a.2.elim cell.ne_nil cell.ne_singleton
      rw [dj lit rep last,or_iff_right skip,or_iff_left (cell.ne_low 3 (by decide))]
      simp only [cell.ne_tail,and_false,or_false]
      by_cases e : s = cls 14
      · simpa only [e,rep.some,universal lit,iff_true,true_and,and_true] using full lit z
      · simp [e]
    | emptyCell =>
      simpa +decide [clsEq,singleton_classes lit,noInstances lit] using empty lit z
    | mixed =>
      simpa +decide [clsEq,clsNotNil,mixed_classes lit,universal lit] using full lit z
    | classTriple =>
      apply iff_of_false (by simp +decide [clsEq,clsNotNil])
      exact fun e => SeparatedClasses.absent lit z ⟨e.1,e.2.2⟩
    | classPair =>
      simpa +decide [clsEq,clsNotNil,SeparatedClasses.disjoint2 lit,noInstances lit]
        using SeparatedClasses.property_iff lit z
    | dataKey =>
      exact iff_of_false (by simp +decide [clsEq,clsNotNil])
        (fun a => notClassData lit (a.2.1.1 _ List.mem_cons_self))
    | property h rep _ =>
      apply iff_of_false _ (fun a => notClassTop lit (a.2.1.1 _ rep.member))
      rcases h with rfl | rfl <;> simp +decide [clsEq,clsNotNil]
    | distinct h last _ _ _ =>
      apply iff_of_false _ (fun a => notClassNil lit (a.2.1.1 _ last))
      rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil]
    | individual h rep _ =>
      apply iff_of_false _ (fun a => notClassNil lit (a.2.1.1 _ rep.member))
      rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil]
  allDifferent := distinct lit
  distinctMembers := distinct lit
  allDisjointClasses := classesGroupIff lit
  allDisjointProperties := propertiesGroupIff lit

theorem relations : RelationTables J := relational lit (Expanded.relations lit)

/-- Four heads admit all-property readings here, including rdf:nil. -/
private inductive ChainReading : U M → List (U M) → Prop where
  | empty : ChainReading nil []
  | universal {s ps} (hp : s = cls 6 ∨ s = cls 7) (rep : Repeats (prop 13) ps) :
      ChainReading s ps
  | dataKey : ChainReading (cls 17) [prop 17]
  | untyped {s ps} (ne : ¬ ((s = nil ∨ s = cls 6 ∨ s = cls 7) ∨ s = cls 17))
      (bad : ¬ (∀ q ∈ ps, icext J q ((J).iIri RDFS.rdfProperty))) : ChainReading s ps

/-- Interpretation invariant.
Says: every sequence is empty, repeats the universal property, contains
only the data key, or fails the property typing requirement.
Does not say: OWL restricts other interpretations to these cases. -/
private theorem chainCases (s : U M) (ps : List (U M)) (read : SeqIs J s ps) :
    ChainReading lit s ps := by
  cases sequences lit read with
  | nilList => exact .empty
  | property h rep _ => exact .universal h rep
  | dataKey => exact .dataKey
  | universalCell cell rep _ =>
    exact .untyped (by simp [cell.ne_nil,cell.ne_low 6 (by decide),
      cell.ne_low 7 (by decide),cell.ne_dataKey]) (fun k => notProperty lit 4 (k _ rep.member))
  | emptyCell =>
    exact .untyped (by simp +decide [clsEq,clsNotNil])
      (fun k => notProperty lit 5 (k _ List.mem_cons_self))
  | mixed =>
    exact .untyped (by simp +decide [clsEq,clsNotNil])
      (fun k => notProperty lit 4 (k _ List.mem_cons_self))
  | classTriple =>
    exact .untyped (by simp +decide [clsEq,clsNotNil])
      (fun k => notProperty lit 0 (k _ List.mem_cons_self))
  | classPair =>
    exact .untyped (by simp +decide [clsEq,clsNotNil])
      (fun k => notProperty lit 1 (k _ List.mem_cons_self))
  | distinct h last _ _ _ =>
    refine .untyped ?_ (fun k => notPropertyNil lit (k _ last))
    rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil]
  | individual h rep _ =>
    refine .untyped ?_ (fun k => notPropertyNil lit (k _ rep.member))
    rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil]

/-- Interpretation invariant.
Says: this chain uses the subproperty relation, including facets.
Does not say: properties with the same tag always have the same superproperties. -/
private theorem dataChain (q : U M) :
    edge 18 q (cls 17) ↔ (J).iext ((J).iIri rdfsSubPropertyOf) (prop 17) q := by
  change _ ↔ (I).iext (prop 3) (prop 17) q
  rw [chain_link,prop_edge,subP_edge,subP]
  simp +decide [clsEq,clsNotNil]

/-- Interpretation invariant.
Says: the data property relates values only to the one subject rdf:nil,
so it satisfies the key condition on every class in this interpretation.
Does not say: every data property is inverse functional. -/
private theorem dataKeyCondition (c : U M) : KeyCondition J c [prop 17] := by
  apply SingletonProperty.key_of_inverse_functional _ List.mem_cons_self
  intro x y z left right
  have source (a : U M) (e : (J).iext (prop 17) a z) : a = nil :=
    ((data_link a z).mp ((prop_edge lit 17 a z).mp e)).1
  exact (source x left).trans (source y right).symm

private theorem propertyLaws (h : PropertyTables I) : PropertyTables J where
  chain q s ps read := by
    cases chainCases lit s ps read with
    | empty => exact h.chain q nil [] rfl
    | universal hp rep =>
      change (I).iext (prop 18) q s ↔ _
      rw [prop_edge,chain_chain _ _ hp]
      exact PropertyList.chain lit q rep
    | dataKey =>
      change (I).iext (prop 18) q (cls 17) ↔ _
      rw [prop_edge,dataChain lit]
      exact SingletonProperty.subproperty_iff (relations lit) _ _
    | untyped ne bad =>
      change (I).iext (prop 18) q s ↔ _
      rw [prop_edge,chain_link]
      exact iff_of_false (fun e => ne (e.imp (fun a => a.imp And.right And.right) And.right))
        (fun a => bad a.2.1)
  inverse := h.inverse
  functional := h.functional
  inverseFunctional := h.inverseFunctional
  reflexive := h.reflexive
  irreflexive := h.irreflexive
  symmetric := h.symmetric
  asymmetric := h.asymmetric
  transitive := h.transitive
  hasKey c s ps read := by
    cases chainCases lit s ps read with
    | empty => exact h.hasKey c nil [] rfl
    | universal hp rep =>
      have ne : s ≠ cls 17 := by rcases hp with rfl | rfl <;> intro e <;> cases e
      change (I).iext (prop 19) c s ↔ _
      rw [prop_edge,key_link,or_iff_left (fun a => ne a.2),and_iff_left (Or.inr hp)]
      exact PropertyList.key lit c rep
    | dataKey =>
      change (I).iext (prop 19) c (cls 17) ↔ _
      have typed : icext J (prop 17) ((J).iIri RDFS.rdfProperty) := isProperty lit 17
      rw [prop_edge,key_link]
      simp +decide [clsEq,clsNotNil,typed,dataKeyCondition lit]
      exact (classOf lit 0 c).symm
    | untyped ne bad =>
      change (I).iext (prop 19) c s ↔ _
      rw [prop_edge,key_link]
      exact iff_of_false (fun e => ne (e.imp And.right And.right)) (fun a => bad a.2.1)
  negativeIndividual := h.negativeIndividual
  negativeIndividualWitness := h.negativeIndividualWitness
  negativeValue := h.negativeValue
  negativeValueWitness := h.negativeValueWitness

theorem properties : PropertyTables J := propertyLaws lit (property_tables lit)

#print axioms relations
#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
