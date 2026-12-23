/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.4–5.5 and 5.9–5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Graphs are sets. The positions in the sequence read at a list head
are significant, including repeated denotations. These results concern
an arbitrary interpretation, with no construction of a list assumed.
-/
import L4Factoidal.OWL.RdfBased.BooleanTables
import L4Factoidal.OWL.RdfBased.RelationTables

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF RL

/-- A nonempty sequence whose entries denote a single resource.
Different input names can give this same semantic situation. -/
def Repeats {α : Type} (x : α) (xs : List α) : Prop :=
  ∀ y, y ∈ xs ↔ y = x

namespace Repeats

variable {i : RDF.Interp} {s c : i.idom} {xs : List i.idom}

theorem member {α : Type} {x : α} {ys : List α} (h : Repeats x ys) : x ∈ ys :=
  (h x).mpr rfl

theorem all {α : Type} {x : α} {ys : List α} (h : Repeats x ys) {P : α → Prop} :
    (∀ y ∈ ys, P y) ↔ P x :=
  ⟨fun a => a _ h.member,fun a y mem => (h y).mp mem ▸ a⟩

theorem some {α : Type} {x : α} {ys : List α} (h : Repeats x ys) {P : α → Prop} :
    (∃ y ∈ ys, P y) ↔ P x :=
  ⟨fun ⟨y,mem,py⟩ => (h y).mp mem ▸ py,fun a => ⟨x,h.member,a⟩⟩

theorem single {α : Type} {x : α} {ys : List α} (h : Repeats x ys) :
    ys.Nodup ↔ ys = [x] := by
  refine ⟨?_,by rintro rfl; simp⟩
  intro nd
  cases ys with
  | nil => exact (List.not_mem_nil h.member).elim
  | cons a as =>
    have e := (h a).mp (by simp)
    subst a
    cases as with
    | nil => rfl
    | cons b bs =>
      have e := (h b).mp (by simp)
      exact ((List.nodup_cons.mp nd).1 (by simp [e])).elim

/-- Two occurrences of the same inhabited class cannot be disjoint.
An empty class can occupy arbitrarily many positions. -/
theorem disjoint (h : Repeats c xs) (typed : icext i c (i.iIri RDFS.rdfsClass)) :
    RelationTables.DisjointClasses i xs ↔ xs = [c] ∨ ∀ x, ¬ icext i x c := by
  constructor
  · intro dj
    by_cases one : xs = [c]
    · exact .inl one
    right
    intro x hx
    cases xs with
    | nil => exact List.not_mem_nil h.member
    | cons a as =>
      have eq := (h a).mp (by simp)
      cases as with
      | nil => exact one (by rw [eq])
      | cons b bs =>
        have eq' := (h b).mp (by simp)
        subst a b
        exact dj.2 ⟨0,by simp⟩ ⟨1,by simp⟩ (fun e => Nat.zero_ne_one (congrArg Fin.val e)) x hx hx
  · refine fun condition => ⟨h.all.mpr typed,?_⟩
    rcases condition with rfl | empty
    · intro j k ne
      have unique : ∀ u v : Fin 1, u = v := by decide +kernel
      exact (ne (unique j k)).elim
    · intro j _ _ x hx
      have eq := (h _).mp (List.get_mem xs j)
      exact (empty x (eq ▸ hx)).elim

theorem intersection (h : Repeats c xs) (b : BooleanTables i)
    (read : SeqIs i s xs) (z : i.idom) :
    i.iext (i.iIri owlIntersectionOf) z s ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ icext i c (i.iIri RDFS.rdfsClass) ∧
      ∀ x, icext i x z ↔ icext i x c := by
  rw [b.intersectionOf z s xs read]
  simp only [h.all]

theorem union (h : Repeats c xs) (b : BooleanTables i)
    (read : SeqIs i s xs) (z : i.idom) :
    i.iext (i.iIri owlUnionOf) z s ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ icext i c (i.iIri RDFS.rdfsClass) ∧
      ∀ x, icext i x z ↔ icext i x c := by
  rw [b.unionOf z s xs read]
  simp only [h.all,h.some]

theorem enumeration (h : Repeats c xs) (b : BooleanTables i)
    (read : SeqIs i s xs) (z : i.idom) :
    i.iext (i.iIri owlOneOf) z s ↔
      icext i z (i.iIri RDFS.rdfsClass) ∧ ∀ x, icext i x z ↔ x = c := by
  rw [b.oneOf z s xs read]
  exact and_congr Iff.rfl (forall_congr' fun x => iff_congr Iff.rfl (h x))

#print axioms single
#print axioms disjoint
#print axioms intersection
#print axioms union
#print axioms enumeration
end Repeats
end L4Factoidal.OWL.RdfBased
