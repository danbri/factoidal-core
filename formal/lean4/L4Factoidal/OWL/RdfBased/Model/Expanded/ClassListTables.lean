/-
OWL 2 RDF-Based Semantics, Tables 5.4–5.6 and 5.8–5.15.
Every reading of a nonempty collection here consists of one or
more occurrences of the universal class. Class equivalence only
determines the answer in this model because of its particular
extensions. Table 5.10 still distinguishes repeated positions.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.Relations
import L4Factoidal.OWL.RdfBased.Model.Expanded.Properties

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

theorem full (z : U M) :
    z = cls 4 ↔ icext J z ((J).iIri RDFS.rdfsClass) ∧ ∀ x, icext J x z :=
  (full_class z).trans (and_congr (classOf lit 0 z).symm
    (forall_congr' fun x => (icext_iff lit x z).symm))

theorem empty (z : U M) :
    z = cls 5 ↔ icext J z ((J).iIri RDFS.rdfsClass) ∧ ∀ x, ¬ icext J x z :=
  (empty_class z).trans (and_congr (classOf lit 0 z).symm
    (forall_congr' fun x => not_congr (icext_iff lit x z).symm))

theorem typed : icext J (cls 4) ((J).iIri RDFS.rdfsClass) := isClass lit 4

theorem notProperty : ¬ icext J (cls 4) ((J).iIri RDFS.rdfProperty) :=
  fun h => (by unfold Mem; decide +kernel : ¬ Mem (ext 1) (cc 4)) ((classOf lit 1 _).mp h)

private theorem notDatatype : ¬ icext J (cls 4) ((J).iIri RDFS.rdfsDatatype) :=
  fun h => (by unfold Mem; decide +kernel : ¬ Mem (ext 3) (cc 4)) ((classOf lit 3 _).mp h)

private theorem notLiteral : ¬ icext J (cls 4) ((J).iIri RDFS.rdfsLiteral) :=
  fun h => (by unfold Mem; decide +kernel : ¬ Mem (ext 2) (cc 4)) ((classOf lit 2 _).mp h)

/-- In this domain no class has precisely the universal class
resource as its sole member. -/
private theorem noSingleton (z : U M) {xs : List (U M)} (rep : Repeats (cls 4) xs)
    (hz : icext J z ((J).iIri RDFS.rdfsClass)) (eq : ∀ x, icext J x z ↔ x ∈ xs) : False := by
  have unique (x : U M) (hx : typ x z) : x = cls 4 :=
    (rep x).mp ((eq x).mp ((icext_iff lit x z).mpr hx))
  have small := (key_class z).mpr ⟨(classOf lit 0 z).mp hz,
    fun x y hx hy => (unique x hx).trans (unique y hy).symm⟩
  have cert : ∀ k : Kind, (k = 5 ∨ k = 7 ∨ k = 8) → ¬ Mem (ext k) (cc 4) := by
    unfold Mem
    decide +kernel
  have h := (eq _).mpr rep.member
  rcases small with rfl | rfl | rfl
  · exact cert 5 (.inl rfl) ((classOf lit 5 _).mp h)
  · exact cert 7 (.inr (.inl rfl)) ((classOf lit 7 _).mp h)
  · exact cert 8 (.inr (.inr rfl)) ((classOf lit 8 _).mp h)

private theorem nonempty {s : U M} {xs : List (U M)} (read : SeqIs J s xs) (ne : xs ≠ []) :
    cls 4 ∈ xs := by
  rcases sequences lit read with ⟨_,e⟩ | ⟨_,rep,_⟩
  · exact (ne e).elim
  · exact rep.member

private theorem noCell : ¬ Cell (M := M) nil := fun h => h.ne_nil rfl

theorem boolean : BooleanTables J where
  intersectionOf z s cs read := by
    rw [inter]
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,_⟩
    · simpa using full lit z
    · simpa only [cell,or_true,and_true,rep.all,typed lit,universal lit,iff_true,true_and]
        using full lit z
  datatypeIntersection _ _ _ read ne types _ :=
    (notDatatype lit (types _ (nonempty lit read ne))).elim
  unionOf z s cs read := by
    rw [union]
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,_⟩
    · simpa [noCell] using empty lit z
    · simpa only [cell,cell.ne_nil,and_true,and_false,false_or,rep.all,rep.some,typed lit,
        universal lit,iff_true,true_and] using full lit z
  datatypeUnion _ _ _ read ne types _ :=
    (notDatatype lit (types _ (nonempty lit read ne))).elim
  complementOf := (Expanded.boolean lit).complementOf
  datatypeComplementOf := (Expanded.boolean lit).datatypeComplementOf
  oneOf z s xs read := by
    change (I).iext (prop 16) z s ↔ _
    rw [prop_edge,empty_link]
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,_⟩
    · simpa using empty lit z
    · exact iff_of_false (fun h => cell.ne_nil h.2) (fun h => noSingleton lit z rep h.1 h.2)
  datatypeOneOf _ _ _ read ne types _ :=
    (notLiteral lit (types _ (nonempty lit read ne))).elim

#print axioms boolean
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
