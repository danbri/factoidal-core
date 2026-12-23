/-
OWL 2 RDF-Based Semantics (2012), §5 and Tables 5.4–5.5, 5.8–5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

In this interpretation rdf:rest permits a loop before the two
terminal cells. The first cell admits arbitrarily long finite
sequences. We check every reading by comparison with one in the
collection model. Equal sets of entries alone would not suffice for
owl:AllDifferent, so we also compare distinctness of positions.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListRelations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
open L4Factoidal.RDF RL

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp lit

private theorem fixed (x : U M) (i : Point) (nd : dup i = false) :
    tag x = i ↔ x = .base i :=
  ⟨fun h => pin h (h.symm ▸ nd),by rintro rfl; rfl⟩

theorem rest (s t : U M) :
    (J).iext (prop 32) s t ↔ (s = cls 0 ∧ (t = cls 0 ∨ t = cls 1)) ∨
      (s = cls 1 ∧ t = cls 2) ∨ (s = cls 2 ∧ t = nil) := by
  have cert : ∀ i j : Point, Rel (lo 32) i j ↔
      (i = cc 0 ∧ (j = cc 0 ∨ j = cc 1)) ∨ (i = cc 1 ∧ j = cc 2) ∨
      (i = cc 2 ∧ j = 45) := by
    unfold Rel
    decide +kernel
  change (model M lit).iext (prop 32) s t ↔ _
  rw [prop_edge,ordinary (by decide),cert,fixed s (cc 0) (by decide),
    fixed t (cc 0) (by decide),fixed t (cc 1) (by decide),
    fixed s (cc 1) (by decide),fixed t (cc 2) (by decide),
    fixed s (cc 2) (by decide),fixed t 45 (by decide)]
  rfl

/-- A finite list can traverse the loop any number of times before
following the two terminal cells. Every entry denotes rdf:nil. -/
theorem threePlus (k : Nat) :
    SeqIs J (cls 0) (List.replicate (k + 3) nil) := by
  induction k with
  | zero =>
    change SeqIs J (cls 0) [nil,nil,nil]
    exact ⟨cls 1,ClassList.enum_first lit 0 (.inl rfl),
      (rest lit _ _).mpr (.inl ⟨rfl,.inr rfl⟩),
      cls 2,ClassList.enum_first lit 1 (.inr (.inl rfl)),
      (rest lit _ _).mpr (.inr (.inl ⟨rfl,rfl⟩)),
      nil,ClassList.enum_first lit 2 (.inr (.inr rfl)),
      (rest lit _ _).mpr (.inr (.inr ⟨rfl,rfl⟩)),rfl⟩
  | succ k ih =>
    change SeqIs J (cls 0) (nil :: List.replicate (k + 3) nil)
    exact ⟨cls 0,ClassList.enum_first lit 0 (.inl rfl),
      (rest lit _ _).mpr (.inl ⟨rfl,.inl rfl⟩),ih⟩

theorem six : SeqIs J (cls 0) [nil,nil,nil,nil,nil,nil] := threePlus lit 3

private theorem endOfList {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    xs = [] ↔ s = nil := by
  cases xs with
  | nil => exact iff_of_true rfl read
  | cons =>
    obtain ⟨t,_,edge,_⟩ := read
    refine iff_of_false (List.cons_ne_nil _ _) ?_
    rintro rfl
    rcases (rest lit _ _).mp edge with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;>
      exact ClassList.clsNotNil _ h.symm

private theorem repeats {s x : U M} {xs : List (U M)} (read : SeqIs J s (x :: xs)) :
    Repeats nil (x :: xs) := by
  have entry {s x : U M} {xs : List (U M)} (r : SeqIs J s (x :: xs)) : x = nil := by
    obtain ⟨t,hd,edge,_⟩ := r
    have e := (ClassList.first lit s x).mp hd
    apply (fixed x 45 (by decide)).mp
    rcases (rest lit _ _).mp edge with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      exact (Option.some.inj e).symm
  induction xs generalizing s x with
  | nil =>
    intro y
    rw [entry read,List.mem_singleton]
  | cons _ _ ih =>
    have eq := entry read
    obtain ⟨_,_,_,tail⟩ := read
    intro y
    rw [List.mem_cons,eq,ih tail y,or_self]

private theorem oldLast : SeqIs I (cls 2) [nil] :=
  ⟨nil,ClassList.enum_first lit 2 (.inr (.inr rfl)),
    ClassList.enum_rest lit _ _ (.inr (.inr ⟨rfl,rfl⟩)),rfl⟩

private theorem oldTwo : SeqIs I (cls 1) [nil,nil] :=
  ⟨cls 2,ClassList.enum_first lit 1 (.inr (.inl rfl)),
    ClassList.enum_rest lit _ _ (.inr (.inl ⟨rfl,rfl⟩)),oldLast lit⟩

private theorem oldThree : SeqIs I (cls 0) [nil,nil,nil] :=
  ⟨cls 1,ClassList.enum_first lit 0 (.inl rfl),
    ClassList.enum_rest lit _ _ (.inl ⟨rfl,rfl⟩),oldTwo lit⟩

/-- A correspondence specific to these two interpretations. In the
nonempty case neither reading is a list of classes or of properties,
because both contain rdf:nil. In particular this comparison does not
reduce arbitrary OWL property paths to sets of entries. -/
theorem sequences {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    ∃ ys, SeqIs I s ys ∧ (∀ x, x ∈ ys ↔ x ∈ xs) ∧ (ys.Nodup ↔ xs.Nodup) ∧
      ((ys = [] ∧ xs = []) ∨ (nil ∈ ys ∧ nil ∈ xs)) := by
  cases xs with
  | nil => exact ⟨[],read,fun _ => Iff.rfl,Iff.rfl,.inl ⟨rfl,rfl⟩⟩
  | cons x xs =>
    have rep := repeats lit read
    obtain ⟨t,_,edge,tail⟩ := read
    have nd : (x :: xs).Nodup ↔ t = nil := by
      rw [rep.single,List.cons.injEq,and_iff_right ((rep x).mp List.mem_cons_self),endOfList lit tail]
    rcases (rest lit _ _).mp edge with ⟨rfl,loop⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨_,oldThree lit,fun y => ?_,?_,.inr ⟨List.mem_cons_self,rep.member⟩⟩
      · rw [rep y]
        simp
      · rw [nd]
        rcases loop with rfl | rfl <;> simp [ClassList.clsNotNil]
    · refine ⟨_,oldTwo lit,fun y => ?_,?_,.inr ⟨List.mem_cons_self,rep.member⟩⟩
      · rw [rep y]
        simp
      · rw [nd]
        simp [ClassList.clsNotNil]
    · refine ⟨_,oldLast lit,fun y => ?_,?_,.inr ⟨List.mem_cons_self,rep.member⟩⟩
      · rw [rep y]
        simp
      · rw [nd]
        simp

private theorem nonempty {xs ys : List (U M)}
    (cases : (ys = [] ∧ xs = []) ∨ (nil ∈ ys ∧ nil ∈ xs)) (ne : xs ≠ []) : ys ≠ [] := by
  rcases cases with ⟨_,rfl⟩ | ⟨mem,_⟩
  · contradiction
  · rintro rfl
    exact List.not_mem_nil mem

theorem boolean : BooleanTables J where
  intersectionOf z s cs read := by
    obtain ⟨ys,old,mem,_⟩ := sequences lit read
    have row := (ClassList.boolean lit).intersectionOf z s ys old
    simp only [mem] at row
    exact row
  datatypeIntersection z s ds read ne types edge := by
    obtain ⟨ys,old,mem,_,same⟩ := sequences lit read
    exact (ClassList.boolean lit).datatypeIntersection z s ys old (nonempty same ne)
      (fun y h => types y ((mem y).mp h)) edge
  unionOf z s cs read := by
    obtain ⟨ys,old,mem,_⟩ := sequences lit read
    have row := (ClassList.boolean lit).unionOf z s ys old
    simp only [mem] at row
    exact row
  datatypeUnion z s ds read ne types edge := by
    obtain ⟨ys,old,mem,_,same⟩ := sequences lit read
    exact (ClassList.boolean lit).datatypeUnion z s ys old (nonempty same ne)
      (fun y h => types y ((mem y).mp h)) edge
  complementOf := (ClassList.boolean lit).complementOf
  datatypeComplementOf := (ClassList.boolean lit).datatypeComplementOf
  oneOf z s es read := by
    obtain ⟨ys,old,mem,_⟩ := sequences lit read
    have row := (ClassList.boolean lit).oneOf z s ys old
    simp only [mem] at row
    exact row
  datatypeOneOf z s vs read ne types edge := by
    obtain ⟨ys,old,mem,_,same⟩ := sequences lit read
    exact (ClassList.boolean lit).datatypeOneOf z s ys old (nonempty same ne)
      (fun y h => types y ((mem y).mp h)) edge

private theorem transfer (h : RelationTables I) : RelationTables J where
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
    obtain ⟨ys,old,_,_,same⟩ := sequences lit read
    rcases same with ⟨rfl,rfl⟩ | ⟨left,right⟩
    · exact h.disjointUnionOf z s [] old
    exact iff_of_false
      (fun e => ClassList.notClassNil lit (((h.disjointUnionOf z s ys old).mp e).2.1.1 _ left))
      (fun a => ClassList.notClassNil lit (a.2.1.1 _ right))
  allDifferent s xs read := by
    obtain ⟨ys,old,_,distinct,_⟩ := sequences lit read
    exact (h.allDifferent s ys old).trans distinct
  distinctMembers s xs read := by
    obtain ⟨ys,old,_,distinct,_⟩ := sequences lit read
    exact (h.distinctMembers s ys old).trans distinct
  allDisjointClasses s xs read := by
    obtain ⟨ys,old,_,_,same⟩ := sequences lit read
    rcases same with ⟨rfl,rfl⟩ | ⟨left,right⟩
    · exact h.allDisjointClasses s [] old
    exact iff_of_false
      (fun e => ClassList.notClassNil lit (((h.allDisjointClasses s ys old).mp e).1 _ left))
      (fun a => ClassList.notClassNil lit (a.1 _ right))
  allDisjointProperties s xs read := by
    obtain ⟨ys,old,_,_,same⟩ := sequences lit read
    rcases same with ⟨rfl,rfl⟩ | ⟨left,right⟩
    · exact h.allDisjointProperties s [] old
    exact iff_of_false
      (fun e => ClassList.notPropertyNil lit (((h.allDisjointProperties s ys old).mp e).1 _ left))
      (fun a => ClassList.notPropertyNil lit (a.1 _ right))

theorem relations : RelationTables J := transfer lit (ClassList.relations lit)

#print axioms rest
#print axioms threePlus
#print axioms six
#print axioms sequences
#print axioms boolean
#print axioms relations
end L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
