/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4 and 5.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The list readings are inherited. No entry is the class of inverse
functional properties. None of the Boolean expressions defined by a
list can denote that class either. The identity and inequality relations
agree on every operand occurring in such a list and differ on inverse
functionality, both before and after the change to the restriction link.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedClassComparisons
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedNames
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListRelations

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF RL

variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp n lit

/-- Preservation.
Says: every reading in the new interpretation is an old reading.
Does not say: all resources admit sequence readings. -/
theorem classRead {s : U M} {xs : List (U M)} (read : SeqIs J s xs) : SeqIs I s xs := by
  induction xs generalizing s with
  | nil => exact read
  | cons x xs ih =>
    obtain ⟨t,first,rest,tail⟩ := read
    exact ⟨t,first,rest,ih tail⟩

/-- Domain of a projection of the finite list mask. -/
def listed (i : Point) := ∃ j : Point, (ClassList.contents j).head? = some i
instance (i : Point) : Decidable (listed i) := by unfold listed; infer_instance

/-- Model invariant.
Says: each term in a represented sequence occurs as a first value.
Does not say: the head is the only possible starting point. -/
theorem entryListed {s : U M} {xs : List (U M)} (read : SeqIs I s xs)
    {x : U M} (hx : x ∈ xs) : listed (tag x) := by
  induction xs generalizing s with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨t,first,_,tail⟩ := read
    rcases List.mem_cons.mp hx with rfl | mem
    · exact ⟨_,(ClassList.first lit s _).mp first⟩
    · exact ih tail mem

/-- Invariance.
Says: every class except the inverse functional properties keeps its extension.
Does not say: all properties keep their extensions. -/
theorem keepType (x : U M) {c : U M} (h : tag c ≠ 35) : icext I x c ↔ icext J x c :=
  (membership n lit x c h).symm

/-- Invariance.
Says: the classes used for list operands keep their extensions.
Does not say: the list elements are necessarily classes. -/
theorem entryType (x : U M) {c : U M} (h : listed (tag c)) : icext I x c ↔ icext J x c :=
  keepType n lit x (fun e => (by decide +kernel : ¬ listed 35) (e ▸ h))

/-- Invariance.
Says: typing of all entries by a fixed unchanged class is preserved.
Does not say: this applies to arbitrary classes. -/
theorem allTyped (xs : List (U M)) (k : Kind) (h : cc k ≠ 35) :
    (∀ x ∈ xs, icext I x (cls k)) ↔ ∀ x ∈ xs, icext J x (cls k) :=
  forall_congr' fun x => forall_congr' fun _ => keepType n lit x h

/-- Model equation.
Says: the identity and inequality relations agree on all list operands.
Does not say: these relations have identical sets of types. -/
private theorem agree {c : U M} (h : listed (tag c)) :
    icext I (prop 11) c ↔ icext I (prop 12) c := by
  have test : ∀ i, listed i → (Rel (lo 0) 11 i ↔ Rel (lo 0) 12 i) := by
    unfold Rel
    decide +kernel
  change icext (model M lit) _ _ ↔ icext (model M lit) _ _
  rw [icext_iff,icext_iff]
  cases c with
  | dt _ => simp [typ,prop]
  | _ => exact test _ h

/-- Invariance.
Says: an extension defined by a list operation stays fixed when
it cannot distinguish the identity and inequality relations.
Does not say: arbitrary equality of a pair of memberships suffices
for resources other than these two. -/
private theorem definitionIff (z : U M) (P Q : U M → Prop)
    (same : ∀ x, P x ↔ Q x) (pair : P (prop 11) ↔ P (prop 12)) :
    (∀ x, icext I x z ↔ P x) ↔ ∀ x, icext J x z ↔ Q x := by
  by_cases hz : tag z = 35
  · have eq : z = cls 10 := pin hz (by rw [hz]; decide)
    subst z
    have yes : icext I (prop 11) (cls 10) :=
      (Expanded.classOf lit 10 _).mpr (by rw [member,tag_prop]; unfold Mem; decide +kernel)
    have no : ¬ icext I (prop 12) (cls 10) := fun e =>
      (by unfold Mem; decide +kernel : ¬ Mem (ext 10) (pp 12)) ((Expanded.classOf lit 10 _).mp e)
    have fixed (p : Pred) (ne : pp p ≠ 15) : icext I (prop p) (cls 10) ↔ icext J (prop p) (cls 10) :=
      (icext_iff lit (prop p) (cls 10)).trans (preserved (x := prop p) ne).symm
    apply iff_of_false
    · exact fun h => no ((h _).mpr (pair.mp ((h _).mp yes)))
    · intro h
      have sep := (same _).symm.trans (pair.trans (same _))
      exact no ((fixed 12 (by decide)).mpr
        ((h _).mpr (sep.mp ((h _).mp ((fixed 11 (by decide)).mp yes)))))
  exact forall_congr' fun x => iff_congr (keepType n lit x hz) (same x)

/-- Invariance.
Says: the extension condition for a union agrees on each reading.
Does not say: the interpretation supplies unions for every choice of operands. -/
theorem unionCondition (z : U M) {s : U M} {cs : List (U M)} (read : SeqIs I s cs) :
    (∀ x, icext I x z ↔ ∃ c ∈ cs, icext I x c) ↔
      ∀ x, icext J x z ↔ ∃ c ∈ cs, icext J x c :=
  definitionIff n lit z _ _
    (fun x => exists_congr fun _ => and_congr_right fun hc => entryType n lit x (entryListed lit read hc))
    (exists_congr fun _ => and_congr_right fun hc => agree lit (entryListed lit read hc))

/-- Witness verification.
Says: the interpretation satisfies the Boolean and enumeration rows
for every reading of every sequence.
Does not say: the optional comprehension principles hold. -/
theorem boolean : BooleanTables J where
  intersectionOf z s cs read := by
    have seq := classRead n lit read
    refine ((ClassList.boolean lit).intersectionOf z s cs seq).trans
      (and_congr (keepType n lit z (c := cls 0) (by rw [tag_cls]; decide))
        (and_congr (allTyped n lit cs 0 (by decide)) ?_))
    exact definitionIff n lit z _ _
      (fun x => forall_congr' fun c => forall_congr' fun hc =>
        entryType n lit x (entryListed lit seq hc))
      (forall_congr' fun c => forall_congr' fun hc => agree lit (entryListed lit seq hc))
  datatypeIntersection z s ds read ne typed h :=
    (keepType n lit z (c := cls 3) (by rw [tag_cls]; decide)).mp
      ((ClassList.boolean lit).datatypeIntersection z s ds (classRead n lit read) ne
        ((allTyped n lit ds 3 (by decide)).mpr typed) h)
  unionOf z s cs read := by
    have seq := classRead n lit read
    exact ((ClassList.boolean lit).unionOf z s cs seq).trans
      (and_congr (keepType n lit z (c := cls 0) (by rw [tag_cls]; decide))
        (and_congr (allTyped n lit cs 0 (by decide)) (unionCondition n lit z seq)))
  datatypeUnion z s ds read ne typed h :=
    (keepType n lit z (c := cls 3) (by rw [tag_cls]; decide)).mp
      ((ClassList.boolean lit).datatypeUnion z s ds (classRead n lit read) ne
        ((allTyped n lit ds 3 (by decide)).mpr typed) h)
  complementOf z c := ((ClassList.boolean lit).complementOf z c).trans
    (and_congr (keepType n lit z (c := cls 0) (by rw [tag_cls]; decide))
      (and_congr (keepType n lit c (c := cls 0) (by rw [tag_cls]; decide))
        ((forall_congr' fun x => iff_congr (icext_iff lit x z)
          (not_congr (icext_iff lit x c))).trans
          (binaryTests z c (fun p q => p ↔ ¬ q)))))
  datatypeComplementOf z c edge := (no_link lit z c edge).elim
  oneOf z s es read := by
    have seq := classRead n lit read
    refine ((ClassList.boolean lit).oneOf z s es seq).trans
      (and_congr (keepType n lit z (c := cls 0) (by rw [tag_cls]; decide))
        (definitionIff n lit z _ _ (fun _ => Iff.rfl) ?_))
    exact iff_of_false
      (fun h => (by decide +kernel : ¬ listed (pp 11)) (entryListed lit seq h))
      (fun h => (by decide +kernel : ¬ listed (pp 12)) (entryListed lit seq h))
  datatypeOneOf z s vs read ne typed h :=
    (keepType n lit z (c := cls 3) (by rw [tag_cls]; decide)).mp
      ((ClassList.boolean lit).datatypeOneOf z s vs (classRead n lit read) ne
        ((allTyped n lit vs 2 (by decide)).mpr typed) h)

#print axioms classRead
#print axioms entryListed
#print axioms keepType
#print axioms entryType
#print axioms allTyped
#print axioms unionCondition
#print axioms boolean
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
