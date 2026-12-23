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

private theorem propGroup (s : U M) :
    Group lit 1 s ↔ s = nil ∨ s = cls 7 ∨ s = cls 17 ∨ s = .base 55 ∨
      s = .base 56 ∨ s = .base 57 ∨ s = .base 58 ∨ s = .base 59 := by
  constructor
  · rintro ⟨z,hz,edge⟩
    rcases (members lit _ _).mp edge with ⟨_,h⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact h
    · exact (notProperty lit 4 hz).elim
    · exact (notPropertyNil lit hz).elim
  · exact fun h => ⟨prop 24,isProperty lit 24,(members lit _ _).mpr (.inl ⟨rfl,h⟩)⟩

private theorem anyGroup (s : U M) :
    Group lit 4 s ↔ (s = nil ∨ s = cls 14 ∨ s = cls 15 ∨ s = cls 3 ∨ s = cls 18 ∨ s = cls 19) ∨
      (s = cls 7 ∨ s = cls 17 ∨ s = .base 55 ∨ s = .base 56 ∨ s = .base 57 ∨
       s = .base 58 ∨ s = .base 59) ∨
      s = cls 2 ∨ s = cls 4 ∨ s = cls 5 ∨ s = cls 8 := by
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
      cell.ne_roleTriple,cell.ne_rolePair,cell.ne_roleLast,cell.ne_dataTriple,cell.ne_dataPair,
      cell.ne_dataKey,cell.ne_low 7 (by decide),cell.ne_low 2 (by decide),cell.ne_low 4 (by decide),
      cell.ne_low 5 (by decide),cell.ne_low 8 (by decide),false_or,or_false,rep.single,last]
  | emptyCell => simp
  | mixed => simp +decide [clsEq]
  | classTriple => simp +decide [clsEq]
  | classPair => simp +decide [clsEq]
  | roleTriple | rolePair | roleLast | dataTriple | dataPair => simp +decide [prop,pp]
  | dataKey => simp
  | property h rep last =>
    rw [rep.single,last]
    rcases h with rfl | rfl <;> simp +decide [cls,nil]
  | distinct h _ _ apart _ =>
    exact iff_of_true (.inr (.inr (.inr h))) apart
  | individual h rep last =>
    rw [rep.single,last]
    rcases h with rfl | rfl | rfl <;> simp +decide [cls,nil]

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
  | roleTriple =>
    exact iff_of_false (by simp +decide [cls,nil])
      (fun a => notClassRole lit (a.1 (prop 31) (by simp)))
  | rolePair =>
    exact iff_of_false (by simp +decide [cls,nil])
      (fun a => notClassRole lit (a.1 (prop 31) (by simp)))
  | roleLast =>
    exact iff_of_false (by simp +decide [cls,nil])
      (fun a => notClassRole lit (a.1 (prop 31) (by simp)))
  | dataKey =>
    exact iff_of_false (by simp +decide [cls,nil])
      (fun a => notClassData lit (a.1 _ List.mem_cons_self))
  | dataPair | dataTriple =>
    exact iff_of_false (by simp +decide [cls,nil])
      (fun a => notClassData lit (a.1 (prop 17) (by simp)))
  | property h rep _ =>
    apply iff_of_false _ (fun a => notClassTop lit (a.1 _ rep.member))
    rcases h with rfl | rfl <;> simp +decide [cls,nil]
  | distinct h last _ _ _ =>
    apply iff_of_false _ (fun a => notClassNil lit (a.1 _ last))
    rcases h with rfl | rfl | rfl <;> simp +decide [cls,nil]
  | individual h rep _ =>
    apply iff_of_false _ (fun a => notClassNil lit (a.1 _ rep.member))
    rcases h with rfl | rfl | rfl <;> simp +decide [cls,nil]

/-- Lift pairwise disjointness of property rows in the finite sample
to every pair of resources in the full interpretation. -/
private theorem rolesApart (ps : List Pred)
    (test : ∀ j k : Fin ps.length, j ≠ k →
      Rel (lo 7) (pp (ps.get j)) (pp (ps.get k))) :
    RelationTables.DisjointProperties J (ps.map (prop (M := M))) := by
  constructor
  · intro p hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    exact isProperty lit k
  · intro j k ne x y left right
    have row := test ⟨j.val,by simpa using j.isLt⟩ ⟨k.val,by simpa using k.isLt⟩
      (fun eq => ne (Fin.ext (congrArg (@Fin.val ps.length) eq)))
    simp only [List.get_eq_getElem,List.getElem_map] at left right
    have apart (p q : Pred) (hit : Rel (lo 7) (pp p) (pp q)) :
        ∀ u v, (J).iext (prop p) u v → (J).iext (prop q) u v → False := by
      have claim := (prop_edge lit 7 (prop p) (prop q)).mpr
        ((ordinary (by decide) _ _).mpr hit)
      exact (((Expanded.relations lit).propertyDisjointWith _ _).mp claim).2.2
    exact apart _ _ row x y left right

theorem roleTriple_disjoint :
    RelationTables.DisjointProperties J [prop 17,prop 0,prop 31] :=
  rolesApart lit [17,0,31] (by unfold Rel; decide +kernel)

theorem rolePair_disjoint :
    RelationTables.DisjointProperties J [prop 0,prop 31] :=
  rolesApart lit [0,31] (by unfold Rel; decide +kernel)

/-- Interpretation invariant.
Says: no pair of the three data properties shares a subject and value.
Does not say: their value ranges are disjoint. -/
theorem dataTriple_disjoint :
    RelationTables.DisjointProperties J [prop 34,prop 35,prop 17] :=
  rolesApart lit [34,35,17] (by unfold Rel; decide +kernel)

/-- Interpretation invariant.
Says: the two-property suffix also meets Table 5.10.
Does not say: the group needs an IRI. -/
theorem dataPair_disjoint :
    RelationTables.DisjointProperties J [prop 35,prop 17] :=
  rolesApart lit [35,17] (by unfold Rel; decide +kernel)

private theorem propertiesGroupIff (s : U M) (xs : List (U M)) (read : SeqIs J s xs) :
    Group lit 1 s ↔ RelationTables.DisjointProperties J xs := by
  rw [propGroup]
  cases sequences lit read with
  | nilList => exact iff_of_true (.inl rfl) ⟨by simp,fun j => Fin.elim0 j⟩
  | universalCell cell rep _ =>
    exact iff_of_false (by simp only [cell.ne_nil,cell.ne_low 7 (by decide),
      cell.ne_dataKey,cell.ne_roleTriple,cell.ne_rolePair,cell.ne_roleLast,
      cell.ne_dataTriple,cell.ne_dataPair,or_self,not_false_eq_true])
      (fun a => notProperty lit 4 (a.1 _ rep.member))
  | emptyCell =>
    exact iff_of_false (by simp +decide [cls,nil])
      (fun a => notProperty lit 5 (a.1 _ List.mem_cons_self))
  | mixed =>
    exact iff_of_false (by simp +decide [cls,nil])
      (fun a => notProperty lit 4 (a.1 _ List.mem_cons_self))
  | classTriple =>
    exact iff_of_false (by simp +decide [cls,nil])
      (fun a => notProperty lit 0 (a.1 _ List.mem_cons_self))
  | classPair =>
    exact iff_of_false (by simp +decide [cls,nil])
      (fun a => notProperty lit 1 (a.1 _ List.mem_cons_self))
  | roleTriple => exact iff_of_true (by simp) (roleTriple_disjoint lit)
  | rolePair => exact iff_of_true (by simp) (rolePair_disjoint lit)
  | dataTriple => exact iff_of_true (by simp) (dataTriple_disjoint lit)
  | dataPair => exact iff_of_true (by simp) (dataPair_disjoint lit)
  | roleLast =>
    exact iff_of_true (by simp)
      ((SingletonProperty.disjoint_iff J _).mpr (isProperty lit 31))
  | dataKey =>
    exact iff_of_true (by simp)
      ((SingletonProperty.disjoint_iff J _).mpr (isProperty lit 17))
  | property h rep last =>
    rw [PropertyList.disjoint lit rep,last]
    rcases h with rfl | rfl <;> simp +decide [cls,nil]
  | distinct h last _ _ _ =>
    apply iff_of_false _ (fun a => notPropertyNil lit (a.1 _ last))
    rcases h with rfl | rfl | rfl <;> simp +decide [cls,nil]
  | individual h rep _ =>
    apply iff_of_false _ (fun a => notPropertyNil lit (a.1 _ rep.member))
    rcases h with rfl | rfl | rfl <;> simp +decide [cls,nil]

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
      apply iff_of_false (by simp +decide [cls,nil])
      exact fun e => SeparatedClasses.absent lit z ⟨e.1,e.2.2⟩
    | classPair =>
      simpa +decide [clsEq,clsNotNil,SeparatedClasses.disjoint2 lit,noInstances lit]
        using SeparatedClasses.property_iff lit z
    | roleTriple =>
      exact iff_of_false (by simp +decide [cls,nil])
        (fun a => notClassRole lit (a.2.1.1 (prop 31) (by simp)))
    | rolePair =>
      exact iff_of_false (by simp +decide [cls,nil])
        (fun a => notClassRole lit (a.2.1.1 (prop 31) (by simp)))
    | roleLast =>
      exact iff_of_false (by simp +decide [cls,nil])
        (fun a => notClassRole lit (a.2.1.1 (prop 31) (by simp)))
    | dataKey =>
      exact iff_of_false (by simp +decide [cls,nil])
        (fun a => notClassData lit (a.2.1.1 _ List.mem_cons_self))
    | dataPair | dataTriple =>
      exact iff_of_false (by simp +decide [cls,nil])
        (fun a => notClassData lit (a.2.1.1 (prop 17) (by simp)))
    | property h rep _ =>
      apply iff_of_false _ (fun a => notClassTop lit (a.2.1.1 _ rep.member))
      rcases h with rfl | rfl <;> simp +decide [cls,nil]
    | distinct h last _ _ _ =>
      apply iff_of_false _ (fun a => notClassNil lit (a.2.1.1 _ last))
      rcases h with rfl | rfl | rfl <;> simp +decide [cls,nil]
    | individual h rep _ =>
      apply iff_of_false _ (fun a => notClassNil lit (a.2.1.1 _ rep.member))
      rcases h with rfl | rfl | rfl <;> simp +decide [cls,nil]
  allDifferent := distinct lit
  distinctMembers := distinct lit
  allDisjointClasses := classesGroupIff lit
  allDisjointProperties := propertiesGroupIff lit

theorem relations : RelationTables J := relational lit (Expanded.relations lit)

/-- The well-typed property sequences in this interpretation have
nine possible heads. Each longer mixed or data chain has a suffix
that cannot relate any pair, whatever the earlier steps. -/
inductive ChainReading : U M → List (U M) → Prop where
  | empty : ChainReading nil []
  | universal {s ps} (hp : s = cls 6 ∨ s = cls 7) (rep : Repeats (prop 13) ps) :
      ChainReading s ps
  | single {s : U M} {k : Pred} (h : (s = cls 17 ∧ k = 17) ∨ (s = .base 57 ∧ k = 31)) :
      ChainReading s [prop k]
  | blocked {s : U M} {pre : List (U M)} (head : s = .base 55 ∨ s = .base 56)
      (typed : ∀ q ∈ pre ++ [prop 0,prop 31], icext J q ((J).iIri RDFS.rdfProperty)) :
      ChainReading s (pre ++ [prop 0,prop 31])
  | dataBlocked {s : U M} {pre : List (U M)} (head : s = .base 58 ∨ s = .base 59)
      (typed : ∀ q ∈ pre ++ [prop 35,prop 17], icext J q ((J).iIri RDFS.rdfProperty)) :
      ChainReading s (pre ++ [prop 35,prop 17])
  | untyped {s ps} (ne : ¬ ((s = nil ∨ s = cls 6 ∨ s = cls 7) ∨
      s = cls 17 ∨ s = .base 55 ∨ s = .base 56 ∨ s = .base 57 ∨ s = .base 58 ∨ s = .base 59))
      (bad : ¬ (∀ q ∈ ps, icext J q ((J).iIri RDFS.rdfProperty))) : ChainReading s ps

/-- Interpretation invariant.
Says: the classification covers every reading of these cells.
Does not say: OWL restricts other interpretations to these cases. -/
theorem chainCases (s : U M) (ps : List (U M)) (read : SeqIs J s ps) :
    ChainReading lit s ps := by
  cases sequences lit read with
  | nilList => exact .empty
  | property h rep _ => exact .universal h rep
  | dataKey => exact .single (.inl ⟨rfl,rfl⟩)
  | roleLast => exact .single (.inr ⟨rfl,rfl⟩)
  | rolePair =>
    refine .blocked (pre := []) (.inr rfl) ?_
    simp only [List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) <;> exact isProperty lit _
  | roleTriple =>
    refine .blocked (pre := [prop 17]) (.inl rfl) ?_
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl) <;> exact isProperty lit _
  | dataPair =>
    refine .dataBlocked (pre := []) (.inr rfl) ?_
    simp only [List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) <;> exact isProperty lit _
  | dataTriple =>
    refine .dataBlocked (pre := [prop 34]) (.inl rfl) ?_
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl) <;> exact isProperty lit _
  | universalCell cell rep _ =>
    exact .untyped (by simp [cell.ne_nil,cell.ne_low 6 (by decide),cell.ne_low 7 (by decide),
      cell.ne_dataKey,cell.ne_roleTriple,cell.ne_rolePair,cell.ne_roleLast,
      cell.ne_dataTriple,cell.ne_dataPair])
      (fun k => notProperty lit 4 (k _ rep.member))
  | emptyCell =>
    exact .untyped (by simp +decide [cls,nil])
      (fun k => notProperty lit 5 (k _ List.mem_cons_self))
  | mixed =>
    exact .untyped (by simp +decide [cls,nil])
      (fun k => notProperty lit 4 (k _ List.mem_cons_self))
  | classTriple =>
    exact .untyped (by simp +decide [cls,nil])
      (fun k => notProperty lit 0 (k _ List.mem_cons_self))
  | classPair =>
    exact .untyped (by simp +decide [cls,nil])
      (fun k => notProperty lit 1 (k _ List.mem_cons_self))
  | distinct h last _ _ _ =>
    refine .untyped ?_ (fun k => notPropertyNil lit (k _ last))
    rcases h with rfl | rfl | rfl <;> simp +decide [cls,nil]
  | individual h rep _ =>
    refine .untyped ?_ (fun k => notPropertyNil lit (k _ rep.member))
    rcases h with rfl | rfl | rfl <;> simp +decide [cls,nil]

/-- Both one-property chains are evaluated by the subproperty
relation, including its comparisons with facet properties. -/
private theorem singleChain (q : U M) {s : U M} {k : Pred}
    (h : (s = cls 17 ∧ k = 17) ∨ (s = .base 57 ∧ k = 31)) :
    edge 18 q s ↔ (J).iext ((J).iIri rdfsSubPropertyOf) (prop k) q := by
  change _ ↔ (I).iext (prop 3) (prop k) q
  rw [chain_link,prop_edge,subP_edge,subP]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp +decide [cls,nil]

/-- Here the two properties used in one-element keys each have
rdf:nil as their sole source. -/
theorem singleSource {k : Pred} (hk : k = 17 ∨ k = 31) {x y : U M}
    (e : (J).iext (prop k) x y) : x = nil := by
  rcases hk with rfl | rfl
  · exact ((data_link x y).mp ((prop_edge lit 17 x y).mp e)).1
  · exact ((self_pair x y).mp ((prop_edge lit 31 x y).mp e)).1

/-- No rdf:type edge targets rdf:nil in this model, and the singleton
role can start only at rdf:nil. This uses no restriction on the first
property of the longer list. -/
theorem noTerminalPath (x y : U M) : ¬ PropertyPath J [prop 0,prop 31] x y := by
  intro path
  obtain ⟨z,t,loop⟩ := (PropertyPath.two J _ _ _ _).mp path
  have eq := singleSource lit (.inr rfl) loop
  subst z
  have miss : ∀ j : Point, ¬ Rel (lo 0) j 45 := by unfold Rel; decide +kernel
  exact miss (tag x) ((icext_iff lit x nil).mp t)

/-- Interpretation invariant.
Says: the last two data properties do not compose because rdf:nil is outside LV.
Does not say: OWL generally excludes resources with other roles from LV. -/
theorem noDataPath (x y : U M) : ¬ PropertyPath J [prop 35,prop 17] x y := by
  intro path
  obtain ⟨z,firstStep,lastStep⟩ := (PropertyPath.two J _ _ _ _).mp path
  have eq := singleSource lit (.inl rfl) lastStep
  subst z
  have lv := ((data_right_link x nil).mp ((prop_edge lit 35 x nil).mp firstStep)).2
  exact (by unfold Mem; decide +kernel : ¬ Mem (ext 2) 45) lv

private theorem keyAt (c s : U M)
    (head : s = cls 17 ∨ s = .base 55 ∨ s = .base 56 ∨ s = .base 57 ∨ s = .base 58 ∨ s = .base 59)
    {ps : List (U M)} (typed : ∀ p ∈ ps, icext J p ((J).iIri RDFS.rdfProperty))
    {k : Pred} (hk : k = 17 ∨ k = 31) (mem : prop k ∈ ps) :
    edge 19 c s ↔ icext J c ((J).iIri RDFS.rdfsClass) ∧
      (∀ p ∈ ps, icext J p ((J).iIri RDFS.rdfProperty)) ∧ KeyCondition J c ps := by
  have ne : ¬ (s = nil ∨ s = cls 6 ∨ s = cls 7) := by
    rcases head with rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide [cls,nil]
  have key : KeyCondition J c ps :=
    SingletonProperty.key_of_inverse_functional c mem (fun _ _ _ a b =>
      (singleSource lit hk a).trans (singleSource lit hk b).symm)
  rw [key_link,or_iff_right (fun a => ne a.2),and_iff_left head,
    and_iff_left (And.intro typed key)]
  exact (classOf lit 0 c).symm

private theorem propertyLaws (h : PropertyTables I) : PropertyTables J where
  chain q s ps read := by
    cases chainCases lit s ps read with
    | empty => exact h.chain q nil [] rfl
    | universal hp rep =>
      change (I).iext (prop 18) q s ↔ _
      rw [prop_edge,chain_chain _ _ hp]
      exact PropertyList.chain lit q rep
    | single hs =>
      change (I).iext (prop 18) q s ↔ _
      rw [prop_edge,singleChain lit q hs]
      exact SingletonProperty.subproperty_iff (relations lit) _ _
    | @blocked s pre head typed =>
      have link : edge 18 q s ↔ member 1 q := by
        rcases head with rfl | rfl <;> simp +decide [chain_link,cls,nil]
      change (I).iext (prop 18) q s ↔ _
      rw [prop_edge,link]
      refine ⟨fun hit => ⟨(classOf lit 1 _).mpr hit,typed,?_⟩,fun hit => (classOf lit 1 _).mp hit.1⟩
      intro x y path
      obtain ⟨z,_,last⟩ := (PropertyPath.append J pre _ x y).mp path
      exact (noTerminalPath lit z y last).elim
    | @dataBlocked s pre head typed =>
      have link : edge 18 q s ↔ member 1 q := by
        rcases head with rfl | rfl <;> simp +decide [chain_link,cls,nil]
      change (I).iext (prop 18) q s ↔ _
      rw [prop_edge,link]
      refine ⟨fun hit => ⟨(classOf lit 1 _).mpr hit,typed,?_⟩,fun hit => (classOf lit 1 _).mp hit.1⟩
      intro x y path
      obtain ⟨z,_,last⟩ := (PropertyPath.append J pre _ x y).mp path
      exact (noDataPath lit z y last).elim
    | untyped ne bad =>
      change (I).iext (prop 18) q s ↔ _
      rw [prop_edge,chain_link]
      apply iff_of_false _ (fun a => bad a.2.1)
      rintro (old | data | pair | last | dataPair)
      · exact ne (.inl (old.imp And.right And.right))
      · exact ne (.inr (.inl data.2))
      · exact ne (.inr (.inr (pair.2.imp id Or.inl)))
      · exact ne (.inr (.inr (.inr (.inr (.inl last.2)))))
      · exact ne (.inr (.inr (.inr (.inr (.inr dataPair.2)))))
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
      have ne : ¬ (s = cls 17 ∨ s = .base 55 ∨ s = .base 56 ∨ s = .base 57 ∨
          s = .base 58 ∨ s = .base 59) := by
        rcases hp with rfl | rfl <;> simp +decide [cls]
      change (I).iext (prop 19) c s ↔ _
      rw [prop_edge,key_link,or_iff_left (fun a => ne a.2),and_iff_left (Or.inr hp)]
      exact PropertyList.key lit c rep
    | @single s k hs =>
      change (I).iext (prop 19) c s ↔ _
      rw [prop_edge]
      refine keyAt lit c s ?_ ?_ (k := k) (hs.imp And.right And.right) List.mem_cons_self
      · exact hs.imp And.left (fun a => .inr (.inr (.inl a.1)))
      · intro p mem
        obtain rfl := List.mem_singleton.mp mem
        exact isProperty lit _
    | @blocked s pre head typed =>
      change (I).iext (prop 19) c s ↔ _
      rw [prop_edge]
      exact keyAt lit c s (.inr (head.imp id Or.inl)) typed (k := 31) (.inr rfl) (by simp)
    | @dataBlocked s pre head typed =>
      change (I).iext (prop 19) c s ↔ _
      rw [prop_edge]
      exact keyAt lit c s (.inr (.inr (.inr (.inr head)))) typed (k := 17) (.inl rfl) (by simp)
    | untyped ne bad =>
      change (I).iext (prop 19) c s ↔ _
      rw [prop_edge,key_link]
      exact iff_of_false (fun e => ne (e.imp And.right And.right)) (fun a => bad a.2.1)
  negativeIndividual := h.negativeIndividual
  negativeIndividualWitness := h.negativeIndividualWitness
  negativeValue := h.negativeValue
  negativeValueWitness := h.negativeValueWitness

theorem properties : PropertyTables J := propertyLaws lit (property_tables lit)

#print axioms roleTriple_disjoint
#print axioms rolePair_disjoint
#print axioms dataTriple_disjoint
#print axioms dataPair_disjoint
#print axioms relations
#print axioms chainCases
#print axioms singleSource
#print axioms noTerminalPath
#print axioms noDataPath
#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
