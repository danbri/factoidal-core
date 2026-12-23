/-
OWL 2 RDF-Based Semantics, Tables 5.4–5.6 and 5.8–5.15.
Every reading of a nonempty collection here contains one or more
occurrences of the universal class, or just the empty class. The
particular class extensions of this model determine the answers.
Table 5.10 still distinguishes repeated positions.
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

/-- Model invariant.
Says: none of the original class representatives denotes a property.
Does not say: OWL forbids a class from also denoting a property. -/
theorem notProperty (k : Kind) : ¬ icext J (cls k) ((J).iIri RDFS.rdfProperty) := by
  have cert : ∀ j : Kind, ¬ Mem (ext 1) (cc j) := by unfold Mem; decide +kernel
  exact fun h => cert k ((classOf lit 1 _).mp h)

/-- Model invariant.
Says: a nonempty sequence here repeats one of the two class resources.
Does not say: sequences must in general be homogeneous. -/
theorem readings {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    (s = nil ∧ xs = []) ∨ (s ≠ nil ∧ ∃ k : Kind, (k = 4 ∨ k = 5) ∧
      Repeats (cls k) xs ∧ (xs = [cls k] ↔ s = cls 14 ∨ s = cls 15)) := by
  rcases sequences lit read with h | ⟨cell,rep,last⟩ | ⟨rfl,rfl⟩
  · exact .inl h
  · exact .inr ⟨cell.ne_nil,4,.inl rfl,rep,last.trans (or_iff_left cell.ne_singleton).symm⟩
  · refine .inr ⟨?_,5,.inr rfl,?_,iff_of_true rfl (.inr rfl)⟩
    · intro h
      cases h
    · intro x
      simp

private theorem noData {s : U M} {xs : List (U M)} (read : SeqIs J s xs)
    (ne : xs ≠ []) {d : Kind} (hd : d = 2 ∨ d = 3)
    (types : ∀ x ∈ xs, icext J x (cls d)) : False := by
  rcases readings lit read with ⟨_,rfl⟩ | ⟨_,k,hk,rep,_⟩
  · exact ne rfl
  · have cert : ∀ a b : Kind, (a = 2 ∨ a = 3) → (b = 4 ∨ b = 5) →
        ¬ Mem (ext a) (cc b) := by unfold Mem; decide +kernel
    exact cert d k hd hk ((classOf lit d _).mp (types _ rep.member))

/-- No class in this interpretation contains precisely one class resource. -/
private theorem noSingleton (z : U M) {xs : List (U M)} {a : Kind} (rep : Repeats (cls a) xs)
    (hz : icext J z ((J).iIri RDFS.rdfsClass)) (eq : ∀ x, icext J x z ↔ x ∈ xs) : False := by
  have unique (x : U M) (hx : typ x z) : x = cls a :=
    (rep x).mp ((eq x).mp ((icext_iff lit x z).mpr hx))
  have small := (key_class z).mpr ⟨(classOf lit 0 z).mp hz,
    fun x y hx hy => (unique x hx).trans (unique y hy).symm⟩
  have cert : ∀ j k : Kind, (k = 5 ∨ k = 7 ∨ k = 8) → ¬ Mem (ext k) (cc j) := by
    unfold Mem
    decide +kernel
  have h := (eq _).mpr rep.member
  rcases small with rfl | rfl | rfl
  · exact cert a 5 (.inl rfl) ((classOf lit 5 _).mp h)
  · exact cert a 7 (.inr (.inl rfl)) ((classOf lit 7 _).mp h)
  · exact cert a 8 (.inr (.inr rfl)) ((classOf lit 8 _).mp h)

private theorem noCell : ¬ Cell (M := M) nil := fun h => h.ne_nil rfl
private theorem separate : ¬ Cell (M := M) (cls 15) := fun h => h.ne_singleton rfl
private theorem nilNe : nil (M := M) ≠ cls 15 := by intro h; cases h

/-- Model invariant.
Says: no resource belongs to owl:Nothing.
Does not say: owl:Nothing is absent from the domain. -/
theorem noInstances (x : U M) : ¬ icext J x (cls 5) := ((empty lit _).mp rfl).2 x

private theorem typedEmpty : icext J (cls 5) ((J).iIri RDFS.rdfsClass) := isClass lit 5

theorem boolean : BooleanTables J where
  intersectionOf z s cs read := by
    rw [inter]
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,_⟩ | ⟨rfl,rfl⟩
    · simpa [nilNe] using full lit z
    · simpa only [cell,cell.ne_singleton,or_true,and_true,and_false,or_false,
        rep.all,typed lit,universal lit,iff_true,true_and] using full lit z
    · simpa [separate,Ne.symm (nilNe (M := M)),typedEmpty lit,noInstances lit] using empty lit z
  datatypeIntersection _ _ _ read ne types _ :=
    (noData lit read ne (d := 3) (.inr rfl) types).elim
  unionOf z s cs read := by
    rw [union]
    rcases sequences lit read with ⟨rfl,rfl⟩ | ⟨cell,rep,_⟩ | ⟨rfl,rfl⟩
    · simpa [noCell] using empty lit z
    · simpa only [cell,cell.ne_nil,cell.ne_singleton,or_false,and_true,and_false,false_or,
        rep.all,rep.some,typed lit,universal lit,iff_true,true_and] using full lit z
    · simpa [separate,typedEmpty lit,noInstances lit] using empty lit z
  datatypeUnion _ _ _ read ne types _ :=
    (noData lit read ne (d := 3) (.inr rfl) types).elim
  complementOf := (Expanded.boolean lit).complementOf
  datatypeComplementOf := (Expanded.boolean lit).datatypeComplementOf
  oneOf z s xs read := by
    change (I).iext (prop 16) z s ↔ _
    rw [prop_edge,empty_link]
    rcases readings lit read with ⟨rfl,rfl⟩ | ⟨ne,_,_,rep,_⟩
    · simpa using empty lit z
    · exact iff_of_false (fun h => ne h.2) (fun h => noSingleton lit z rep h.1 h.2)
  datatypeOneOf _ _ _ read ne types _ :=
    (noData lit read ne (d := 2) (.inl rfl) types).elim

#print axioms boolean
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
