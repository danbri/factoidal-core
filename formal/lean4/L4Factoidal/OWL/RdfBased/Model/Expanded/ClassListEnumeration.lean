/-
OWL 2 RDF-Based Semantics (Second Edition), Table 5.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Enumeration depends on membership in the sequence, including when
different positions denote the same resource. This model contains the
singleton class of rdf:nil. The proof checks both directions of the
oneOf condition for every sequence reading in the model.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.SeparatedClasses
import L4Factoidal.OWL.RdfBased.Model.Expanded.Relations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
open L4Factoidal.RDF RL

variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => interp lit

private theorem nilMember : icext J nil (cls 8) :=
  (classOf lit 8 _).mpr (by change (ext 8).testBit 45 = true; decide +kernel)

theorem exactlyNil (x : U M) : icext J x (cls 8) ↔ x = nil := by
  have unique := ((key_class (cls (M := M) 8)).mp (.inr (.inr rfl))).2
  exact ⟨fun h => unique x nil ((icext_iff lit _ _).mp h)
    ((icext_iff lit _ _).mp (nilMember lit)),by rintro rfl; exact nilMember lit⟩

/-- The only other singleton class contains the empty property,
which occurs in none of the lists in this model. -/
private theorem singleton_iff (z : U M) {x : U M} {xs : List (U M)}
    (rep : Repeats x xs) (ne : x ≠ prop 24) :
    (icext J z ((J).iIri RDFS.rdfsClass) ∧ ∀ y, icext J y z ↔ y ∈ xs) ↔
      z = cls 8 ∧ x = nil := by
  constructor
  · rintro ⟨hz,eq⟩
    have only (y : U M) (hy : typ y z) : y = x :=
      (rep y).mp ((eq y).mp ((icext_iff lit y z).mpr hy))
    have small := (key_class z).mpr ⟨(classOf lit 0 z).mp hz,
      fun a b ha hb => (only a ha).trans (only b hb).symm⟩
    rcases small with rfl | rfl | rfl
    · exact (no_members x ((classOf lit 5 _).mp ((eq x).mpr rep.member))).elim
    · have h : icext J (prop 24) (cls 7) :=
        (classOf lit 7 _).mpr (by change (ext 7).testBit 24 = true; decide +kernel)
      exact (ne ((rep _).mp ((eq _).mp h)).symm).elim
    · exact ⟨rfl,((rep _).mp ((eq _).mp (nilMember lit))).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨isClass lit 8,fun y => (exactlyNil lit y).trans (rep y).symm⟩

/-- Every class in this interpretation containing owl:Thing as a member
also contains rdfs:Class. This rules out enumerating certain mixed lists. -/
private theorem noEnumeration (z : U M) {xs : List (U M)} (has : cls 4 ∈ xs)
    (outside : cls 0 ∉ xs) (hz : icext J z ((J).iIri RDFS.rdfsClass))
    (eq : ∀ y, icext J y z ↔ y ∈ xs) : False := by
  have hit := (eq (cls 4)).mpr has
  have extra : icext J (cls 0) z := by
    rcases (ic lit _).mp hz with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have cert : ∀ j : Kind, Mem (ext j) (cc 4) → Mem (ext j) (cc 0) := by
        unfold Mem
        decide +kernel
      exact (classOf lit k _).mpr (cert k ((classOf lit k _).mp hit))
    · obtain ⟨_,e,_⟩ := (icext_iff lit _ _).mp hit
      cases e
  exact outside ((eq _).mp extra)

/-- The two disjoint triples end in properties whose class memberships
also hold for the empty property, absent from both lists and their suffixes. -/
private theorem noRoleEnumeration (z : U M) {xs : List (U M)}
    {k : Pred} (hk : k = 31 ∨ k = 17) (has : prop k ∈ xs)
    (outside : prop 24 ∉ xs) :
    ¬ (icext J z ((J).iIri RDFS.rdfsClass) ∧ ∀ y, icext J y z ↔ y ∈ xs) := by
  rintro ⟨hz,eq⟩
  have hit := (eq (prop k)).mpr has
  have extra : icext J (prop 24) z := by
    rcases (ic lit _).mp hz with ⟨c,rfl⟩ | ⟨t,rfl⟩
    · have cert : ∀ j : Kind, ∀ p : Pred, p = 31 ∨ p = 17 →
          Mem (ext j) (pp p) → Mem (ext j) (pp 24) := by
        unfold Mem
        decide +kernel
      exact (classOf lit c _).mpr (cert c k hk ((classOf lit c _).mp hit))
    · obtain ⟨_,e,_⟩ := (icext_iff lit _ _).mp hit
      cases e
  exact outside ((eq _).mp extra)

private theorem absent (z s : U M) (ne : s ≠ nil)
    (outside : ¬ (s = cls 0 ∨ s = cls 1 ∨ s = cls 2)) : ¬ edge 16 z s := by
  intro hit
  exact ((empty_link _ _).mp hit).elim (fun h => ne h.2) (fun h => outside h.2)

/-- Interpretation witness for Table 5.5.
Says: every sequence reading has exactly the prescribed oneOf edges.
Does not say: arbitrary finite sets have representing classes in the domain. -/
theorem enumeration (z s : U M) (xs : List (U M)) (read : SeqIs J s xs) :
    (J).iext ((J).iIri owlOneOf) z s ↔
      icext J z ((J).iIri RDFS.rdfsClass) ∧ ∀ x, icext J x z ↔ x ∈ xs := by
  change (model M lit).iext (prop 16) z s ↔ _
  rw [prop_edge]
  cases sequences lit read with
  | nilList =>
    rw [empty_at_nil,empty_class]
    simp only [List.not_mem_nil,iff_false]
    exact and_congr (classOf lit 0 _).symm
      (forall_congr' fun x => not_congr (icext_iff lit x _).symm)
  | universalCell cell rep _ =>
    have ne : s ≠ nil := by rintro rfl; exact (by decide : ¬ position 45) cell
    have out : ¬ (s = cls 0 ∨ s = cls 1 ∨ s = cls 2) := by
      rintro (rfl | rfl | rfl)
      · exact (by decide : ¬ position 25) cell
      · exact (by decide : ¬ position 26) cell
      · exact (by decide : ¬ position 27) cell
    rw [singleton_iff lit z rep (by intro h; cases h)]
    exact iff_of_false (absent z s ne out) (by rintro ⟨_,h⟩; cases h)
  | emptyCell =>
    have rep : Repeats (cls (M := M) 5) [cls 5] := by intro x; simp
    rw [singleton_iff lit z rep (by intro h; cases h)]
    exact iff_of_false (absent z _ (by intro h; cases h)
      (by rintro (h|h|h) <;> cases h)) (by rintro ⟨_,h⟩; cases h)
  | mixed =>
    exact iff_of_false (absent z _ (by intro h; cases h)
      (by rintro (h|h|h) <;> cases h)) (fun h =>
        noEnumeration lit z List.mem_cons_self (by
          intro mem
          rcases List.mem_cons.mp mem with he | he
          · cases he
          · cases List.mem_singleton.mp he) h.1 h.2)
  | classTriple =>
    exact iff_of_false (absent z _ (by intro h; cases h)
      (by rintro (h|h|h) <;> cases h)) (SeparatedClasses.noEnumeration3 lit z)
  | classPair =>
    exact iff_of_false (absent z _ (by intro h; cases h)
      (by rintro (h|h|h) <;> cases h)) (SeparatedClasses.noEnumeration2 lit z)
  | distinct h _ has _ outside =>
    have ne : s ≠ nil := by rcases h with rfl | rfl | rfl <;> intro e <;> cases e
    have out : ¬ (s = cls 0 ∨ s = cls 1 ∨ s = cls 2) := by
      rcases h with rfl | rfl | rfl <;> rintro (e|e|e) <;> cases e
    exact iff_of_false (absent z s ne out) (fun a => noEnumeration lit z has outside a.1 a.2)
  | property h rep _ =>
    rw [singleton_iff lit z rep (by intro h; cases h)]
    have ne : s ≠ nil := by rcases h with rfl | rfl <;> intro e <;> cases e
    have out : ¬ (s = cls 0 ∨ s = cls 1 ∨ s = cls 2) := by
      rcases h with rfl | rfl <;> rintro (e|e|e) <;> cases e
    exact iff_of_false (absent z s ne out) (by rintro ⟨_,e⟩; cases e)
  | dataKey =>
    have rep : Repeats (prop (M := M) 17) [prop 17] := by intro x; simp
    rw [singleton_iff lit z rep (by intro h; cases h)]
    exact iff_of_false (absent z _ (by intro h; cases h)
      (by rintro (h|h|h) <;> cases h)) (by rintro ⟨_,h⟩; cases h)
  | roleTriple | rolePair | roleLast =>
    exact iff_of_false (absent z _ (by intro h; cases h)
      (by rintro (h|h|h) <;> cases h))
      (noRoleEnumeration lit z (k := 31) (.inl rfl) (by simp) (by simp +decide [prop]))
  | dataTriple | dataPair =>
    exact iff_of_false (absent z _ (by intro h; cases h)
      (by rintro (h|h|h) <;> cases h))
      (noRoleEnumeration lit z (k := 17) (.inr rfl) (by simp) (by simp +decide [prop]))
  | individual h rep _ =>
    have ne : s ≠ nil := by rcases h with rfl | rfl | rfl <;> intro e <;> cases e
    rw [empty_link,singleton_iff lit z rep (by intro e; cases e)]
    simp only [ne,h,eq_self,and_false,false_or,and_true]

#print axioms enumeration
#print axioms noRoleEnumeration
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
