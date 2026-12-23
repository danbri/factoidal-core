/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.2, 5.4, 5.9,
5.10 and the informative Table 8.2.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The RDF reading of DisjointClasses-003 asks for two anonymous class
resources as well as two negative membership facts. We separate the
extension conditions from the existence of those resources. All
statements below concern an arbitrary interpretation.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.RdfBased.ComplementaryClasses
import L4Factoidal.OWL.RdfBased.Comprehension

namespace L4Factoidal.OWL.RdfBased.TernaryDisjoint
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {p : Parameters i} {cs : List i.idom}
  {s a b c x : i.idom}

/-- Different positions in the same group give a disjointWith
assertion, even when the two positions denote the same class. -/
theorem disjoint_at (h : RelationTables i) (group : RelationTables.DisjointClasses i cs)
    {j k : Fin cs.length} (ne : j ≠ k) :
    i.iext (i.iIri owlDisjointWith) (cs.get j) (cs.get k) :=
  (RelationTables.pair_iff_disjointWith h).mp
    (RelationTables.disjoint_pair (group.1 _ (List.get_mem cs j))
      (group.1 _ (List.get_mem cs k)) (group.2 j k ne))

/-- Negative membership follows from the extension condition alone. -/
theorem excludes_at (group : RelationTables.DisjointClasses i cs)
    {j k : Fin cs.length} (ne : j ≠ k) (mem : icext i x (cs.get j)) :
    ¬ icext i x (cs.get k) :=
  group.2 j k ne x mem

/-- Tables 5.9 and 5.10 agree on a triple and its three pairs. No
pairwise inequality of the class resources is assumed. -/
theorem triple_iff (h : RelationTables i) :
    RelationTables.DisjointClasses i [a,b,c] ↔
      i.iext (i.iIri owlDisjointWith) a b ∧
      i.iext (i.iIri owlDisjointWith) a c ∧
      i.iext (i.iIri owlDisjointWith) b c := by
  constructor
  · intro group
    exact ⟨disjoint_at h group (by decide : (0 : Fin 3) ≠ 1),
      disjoint_at h group (by decide : (0 : Fin 3) ≠ 2),
      disjoint_at h group (by decide : (1 : Fin 3) ≠ 2)⟩
  · rintro ⟨ab,ac,bc⟩
    obtain ⟨ha,hb,left⟩ := (h.disjointWith _ _).mp ab
    obtain ⟨_,hc,right⟩ := (h.disjointWith _ _).mp ac
    have last := ((h.disjointWith _ _).mp bc).2.2
    refine ⟨by simp [ha,hb,hc],?_⟩
    have positions : ∀ j k : Fin 3, j ≠ k →
        (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) ∨
        (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) ∨
        (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) := by decide +kernel
    intro j k ne y
    rcases positions j k ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact left y
    · exact fun hy hx => left y hx hy
    · exact right y
    · exact fun hy hx => right y hx hy
    · exact last y
    · exact fun hy hx => last y hx hy

/-- The sequence head is supplied. Table 5.10 also requires a group
witness at this head whenever the three pair conditions hold. -/
theorem group_iff (h : RelationTables i) (read : SeqIs i s [a,b,c]) :
    (∃ z, icext i z (i.iIri owlAllDisjointClasses) ∧ i.iext (i.iIri owlMembers) z s) ↔
      i.iext (i.iIri owlDisjointWith) a b ∧
      i.iext (i.iIri owlDisjointWith) a c ∧
      i.iext (i.iIri owlDisjointWith) b c :=
  (h.allDisjointClasses s _ read).trans (triple_iff h)

theorem excludes_both (group : RelationTables.DisjointClasses i [a,b,c])
    (mem : icext i x a) : ¬ icext i x b ∧ ¬ icext i x c :=
  ⟨excludes_at group (by decide : (0 : Fin 3) ≠ 1) mem,
    excludes_at group (by decide : (0 : Fin 3) ≠ 2) mem⟩

/-- A resource available to a blank node that denotes an owl:Class
complementary to c, with x asserted as an instance. -/
def Assertion (i : RDF.Interp) (x c : i.idom) : Prop :=
  ∃ z, icext i z (i.iIri owlClass) ∧ i.iext (i.iIri owlComplementOf) z c ∧ icext i x z

/-- Table 5.4 recognises a complement exactly when its extension is
represented by a class in the interpretation. -/
theorem represented_iff (h : SemanticTables i p) (typed : icext i c (i.iIri RDFS.rdfsClass)) :
    (∃ z, i.iext (i.iIri owlComplementOf) z c) ↔
      ∃ z, icext i z (i.iIri owlClass) ∧ ∀ y, icext i y z ↔ ¬ icext i y c := by
  constructor
  · rintro ⟨z,edge⟩
    obtain ⟨hz,_,ext⟩ := (h.boolean.complementOf z c).mp edge
    exact ⟨z,(h.vocabulary.classes.cls.2 z).mpr hz,ext⟩
  · rintro ⟨z,hz,ext⟩
    exact ⟨z,(h.boolean.complementOf z c).mpr
      ⟨(h.vocabulary.classes.cls.2 z).mp hz,typed,ext⟩⟩

theorem assertion_iff (h : SemanticTables i p) :
    Assertion i x c ↔ ¬ icext i x c ∧ ∃ z, i.iext (i.iIri owlComplementOf) z c := by
  constructor
  · rintro ⟨z,_,edge,mem⟩
    exact ⟨(((h.boolean.complementOf z c).mp edge).2.2 x).mp mem,z,edge⟩
  · rintro ⟨miss,z,edge⟩
    obtain ⟨hz,_,ext⟩ := (h.boolean.complementOf z c).mp edge
    exact ⟨z,(h.vocabulary.classes.cls.2 z).mpr hz,edge,(ext x).mpr miss⟩

/-- For every other position the only remaining obligation is the
existence of the complementary class resource. -/
theorem assertion_at_iff (h : SemanticTables i p) (group : RelationTables.DisjointClasses i cs)
    {j k : Fin cs.length} (ne : j ≠ k) (mem : icext i x (cs.get j)) :
    Assertion i x (cs.get k) ↔ ∃ z, i.iext (i.iIri owlComplementOf) z (cs.get k) :=
  (assertion_iff h).trans (and_iff_right (excludes_at group ne mem))

/-- The two blank nodes have independent witnesses. The semantics
does not require their denotations to be distinct. -/
theorem both_iff (h : SemanticTables i p) (group : RelationTables.DisjointClasses i [a,b,c])
    (mem : icext i x a) :
    (Assertion i x b ∧ Assertion i x c) ↔
      (∃ z, i.iext (i.iIri owlComplementOf) z b) ∧
      (∃ z, i.iext (i.iIri owlComplementOf) z c) :=
  and_congr (assertion_at_iff h group (by decide : (0 : Fin 3) ≠ 1) mem)
    (assertion_at_iff h group (by decide : (0 : Fin 3) ≠ 2) mem)

/-- Interpretation-level reading of the RDF conclusion in
DisjointClasses-003, including both class declarations and the
anonymous ontology. The premise ontology supplies its own witness. -/
theorem conclusion_iff (h : SemanticTables i p) {o z : i.idom}
    (ontology : icext i o (i.iIri VocabularyTables.owlOntology))
    (typed : icext i z (i.iIri owlAllDisjointClasses))
    (link : i.iext (i.iIri owlMembers) z s)
    (read : SeqIs i s [a,b,c]) (mem : icext i x a) :
    ((∃ u, icext i u (i.iIri VocabularyTables.owlOntology)) ∧
      icext i b (i.iIri owlClass) ∧ icext i c (i.iIri owlClass) ∧
      Assertion i x b ∧ Assertion i x c) ↔
      (∃ u, i.iext (i.iIri owlComplementOf) u b) ∧
      (∃ u, i.iext (i.iIri owlComplementOf) u c) := by
  have group := (h.relations.allDisjointClasses s _ read).mp ⟨z,typed,link⟩
  have hb := (h.vocabulary.classes.cls.2 b).mpr (group.1 b (by simp))
  have hc := (h.vocabulary.classes.cls.2 c).mpr (group.1 c (by simp))
  exact ⟨fun goal => (both_iff h group mem).mp goal.2.2.2,
    fun existsBoth => ⟨⟨o,ontology⟩,hb,hc,(both_iff h group mem).mpr existsBoth⟩⟩

/-- With the additional Boolean comprehension assumption of
informative Table 8.2, its complement row supplies both resources.
Definition 4.2 does not include that existence assumption. -/
theorem with_comprehension (h : SemanticTables i p) (extra : Comprehension.Booleans i)
    (group : RelationTables.DisjointClasses i [a,b,c]) (mem : icext i x a) :
    Assertion i x b ∧ Assertion i x c :=
  (both_iff h group mem).mpr
    ⟨extra.complementOf b (group.1 b (by simp)),extra.complementOf c (group.1 c (by simp))⟩

#print axioms disjoint_at
#print axioms excludes_at
#print axioms triple_iff
#print axioms group_iff
#print axioms excludes_both
#print axioms represented_iff
#print axioms assertion_iff
#print axioms assertion_at_iff
#print axioms both_iff
#print axioms conclusion_iff
#print axioms with_comprehension
end L4Factoidal.OWL.RdfBased.TernaryDisjoint
