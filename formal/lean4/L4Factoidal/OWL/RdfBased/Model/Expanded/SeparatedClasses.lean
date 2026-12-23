/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.4, 5.5 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

In this interpretation the classes of classes and of properties are
disjoint. The empty class may occur alongside both. These lemmas check
the resulting sequence readings independently of how cells are linked.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListEdges
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.SeparatedClasses
open L4Factoidal.RDF RL

variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => ClassList.interp lit

/-- Check distinct positions, including when different positions might
have the same denotation. The original matrix lifts to all resources. -/
private theorem disjoint (ks : List Kind)
    (test : ∀ j k : Fin ks.length, j ≠ k →
      Rel (lo 8) (cc (ks.get j)) (cc (ks.get k))) :
    RelationTables.DisjointClasses J (ks.map (cls (M := M))) := by
  constructor
  · intro c hc
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
    exact ClassList.isClass lit k
  · intro j k ne x a b
    have row := test ⟨j.val,by simpa using j.isLt⟩ ⟨k.val,by simpa using k.isLt⟩
      (fun eq => ne (Fin.ext (congrArg (@Fin.val ks.length) eq)))
    simp only [List.get_eq_getElem,List.getElem_map] at a b
    exact ((disC_base (M := M) _ _).mpr row).2.2 x
      ((icext_iff lit _ _).mp a) ((icext_iff lit _ _).mp b)

theorem disjoint3 : RelationTables.DisjointClasses J [cls 0,cls 1,cls 5] :=
  disjoint lit [0,1,5] (by unfold Rel; decide +kernel)

theorem disjoint2 : RelationTables.DisjointClasses J [cls 1,cls 5] :=
  disjoint lit [1,5] (by unfold Rel; decide +kernel)

/-- Any class containing both rdfs:Class and rdf:type contains rdf:nil,
which belongs to none of the three classes in the sequence. -/
theorem absent (z : U M) :
    ¬ (icext J z ((J).iIri RDFS.rdfsClass) ∧
      ∀ x, icext J x z ↔ ∃ c ∈ [cls 0,cls 1,cls 5], icext J x c) := by
  rintro ⟨hz,eq⟩
  have first := (eq (cls 0)).mpr ⟨cls 0,by simp,ClassList.isClass lit 0⟩
  have second := (eq (prop 0)).mpr ⟨cls 1,by simp,ClassList.isProperty lit 0⟩
  have extra : icext J nil z := by
    rcases (ic lit _).mp hz with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have cert : ∀ j : Kind, Mem (ext j) (cc 0) → Mem (ext j) (pp 0) → Mem (ext j) 45 := by
        unfold Mem
        decide +kernel
      exact (classOf lit k _).mpr (cert k ((classOf lit k _).mp first) ((classOf lit k _).mp second))
    · obtain ⟨_,e,_⟩ := (icext_iff lit _ _).mp first
      cases e
  obtain ⟨c,hc,hit⟩ := (eq _).mp extra
  have miss : ¬ Mem (ext 0) 45 ∧ ¬ Mem (ext 1) 45 ∧ ¬ Mem (ext 5) 45 := by
    unfold Mem
    decide +kernel
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact miss.1 ((classOf lit 0 _).mp hit)
  · exact miss.2.1 ((classOf lit 1 _).mp hit)
  · exact miss.2.2 ((classOf lit 5 _).mp hit)

/-- A class containing rdf:Property as a member also contains owl:Thing
as a member. Neither sequence can enumerate such a class. -/
private theorem noEnumeration (z : U M) {xs : List (U M)} (has : cls 1 ∈ xs)
    (outside : cls 4 ∉ xs) :
    ¬ (icext J z ((J).iIri RDFS.rdfsClass) ∧ ∀ y, icext J y z ↔ y ∈ xs) := by
  rintro ⟨hz,eq⟩
  have hit := (eq (cls 1)).mpr has
  have extra : icext J (cls 4) z := by
    rcases (ic lit _).mp hz with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have cert : ∀ j : Kind, Mem (ext j) (cc 1) → Mem (ext j) (cc 4) := by
        unfold Mem
        decide +kernel
      exact (classOf lit k _).mpr (cert k ((classOf lit k _).mp hit))
    · obtain ⟨_,e,_⟩ := (icext_iff lit _ _).mp hit
      cases e
  exact outside ((eq _).mp extra)

theorem noEnumeration3 (z : U M) :
    ¬ (icext J z ((J).iIri RDFS.rdfsClass) ∧
      ∀ x, icext J x z ↔ x ∈ [cls 0,cls 1,cls 5]) := by
  apply noEnumeration lit z (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (h | h | h) <;> cases h

theorem noEnumeration2 (z : U M) :
    ¬ (icext J z ((J).iIri RDFS.rdfsClass) ∧
      ∀ x, icext J x z ↔ x ∈ [cls 1,cls 5]) := by
  apply noEnumeration lit z (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (h | h) <;> cases h

theorem noComplement (z : U M) : ¬ (J).iext ((J).iIri owlComplementOf) z (cls 1) := by
  have cert : ∀ j : Point, ¬ Rel (lo 10) j (cc 1) := by
    unfold Rel
    decide +kernel
  intro hit
  exact cert (tag z) ((ordinary (p := 10) (by decide) z (cls 1)).mp
    ((prop_edge lit 10 z (cls 1)).mp hit))

/-- In this model rdf:Property is the unique class whose extension is IP. -/
theorem property_iff (z : U M) :
    z = cls 1 ↔ icext J z ((J).iIri RDFS.rdfsClass) ∧
      ∀ x, icext J x z ↔ icext J x (cls 1) := by
  constructor
  · rintro rfl
    exact ⟨ClassList.isClass lit 1,fun _ => Iff.rfl⟩
  · rintro ⟨hz,eq⟩
    have same : eqC z (cls 1) :=
      ⟨(classOf lit 0 _).mp hz,(classOf lit 0 _).mp (ClassList.isClass lit 1),
       fun x => (icext_iff lit x z).symm.trans ((eq x).trans (icext_iff lit x (cls 1)))⟩
    have cert : ∀ j : Point, Rel (lo 6) j (cc 1) → j = cc 1 := by
      unfold Rel
      decide +kernel
    have atPoint := cert (tag z) (eqC_upper same)
    exact pin atPoint (by rw [atPoint]; decide)

#print axioms disjoint3
#print axioms disjoint2
#print axioms absent
#print axioms noEnumeration3
#print axioms noEnumeration2
#print axioms noComplement
#print axioms property_iff

end L4Factoidal.OWL.RdfBased.Model.Expanded.SeparatedClasses
