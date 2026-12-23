/-
OWL 2 RDF-Based Semantics, Tables 5.4–5.6 and 5.8–5.15.
The model has cells for homogeneous and mixed class lists, property
chains, disjoint property groups, data-property keys, repeated individuals and distinct
individuals. Each proof ranges over all readings, including those
that fail an operand typing condition.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListEnumeration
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

theorem clsEq (a b : Kind) : cls (M := M) a = cls b ↔ a = b := by
  constructor
  · intro e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (U.base.inj e)))
  · rintro rfl
    rfl

theorem clsNotNil (a : Kind) : cls (M := M) a ≠ nil := by
  have cert : ∀ k : Kind, cc k ≠ 45 := by decide +kernel
  exact fun e => cert a (U.base.inj e)

theorem Cell.ne_low {s : U M} (cell : Cell s) (k : Kind) (h : k.val < 9) : s ≠ cls k := by
  have cert : ∀ j : Kind, j.val < 9 → ¬ position (cc j) := by decide +kernel
  rintro rfl
  exact cert k h cell

theorem notClassTop : ¬ icext J (prop 13) ((J).iIri RDFS.rdfsClass) := by
  have cert : ¬ Mem (ext 0) (pp 13) := by unfold Mem; decide +kernel
  exact fun h => cert ((classOf lit 0 _).mp h)

theorem notClassData : ¬ icext J (prop 17) ((J).iIri RDFS.rdfsClass) := by
  have cert : ¬ Mem (ext 0) (pp 17) := by unfold Mem; decide +kernel
  exact fun h => cert ((classOf lit 0 _).mp h)

theorem notClassRole : ¬ icext J (prop 31) ((J).iIri RDFS.rdfsClass) := by
  have cert : ¬ Mem (ext 0) (pp 31) := by unfold Mem; decide +kernel
  exact fun h => cert ((classOf lit 0 _).mp h)

theorem notClassNil : ¬ icext J nil ((J).iIri RDFS.rdfsClass) := by
  have cert : ¬ Mem (ext 0) 45 := by unfold Mem; decide +kernel
  exact fun h => cert ((classOf lit 0 _).mp h)

theorem notPropertyNil : ¬ icext J nil ((J).iIri RDFS.rdfProperty) := by
  have cert : ¬ Mem (ext 1) 45 := by unfold Mem; decide +kernel
  exact fun h => cert ((classOf lit 1 _).mp h)

private theorem typedClass (k : Kind) : icext J (cls k) ((J).iIri RDFS.rdfsClass) :=
  isClass lit k

private theorem noData {s : U M} {xs : List (U M)} (read : SeqIs J s xs)
    (ne : xs ≠ []) {d : Kind} (hd : d = 2 ∨ d = 3)
    (types : ∀ x ∈ xs, icext J x (cls d)) : False := by
  have cert : ∀ a : Kind, (a = 2 ∨ a = 3) →
      ¬ Mem (ext a) (cc 4) ∧ ¬ Mem (ext a) (cc 5) ∧
      ¬ Mem (ext a) (pp 13) ∧ ¬ Mem (ext a) (pp 17) ∧
      ¬ Mem (ext a) (pp 31) ∧ ¬ Mem (ext a) 45 := by unfold Mem; decide +kernel
  obtain ⟨t,b,p,key,role,n⟩ := cert d hd
  cases sequences lit read with
  | nilList => exact ne rfl
  | universalCell _ rep _ => exact t ((classOf lit d _).mp (types _ rep.member))
  | emptyCell => exact b ((classOf lit d _).mp (types _ List.mem_cons_self))
  | mixed => exact t ((classOf lit d _).mp (types _ List.mem_cons_self))
  | classTriple => exact b ((classOf lit d (cls 5)).mp (types (cls 5) (by simp)))
  | classPair => exact b ((classOf lit d (cls 5)).mp (types (cls 5) (by simp)))
  | property _ rep _ => exact p ((classOf lit d _).mp (types _ rep.member))
  | dataKey | dataPair | dataTriple =>
    exact key ((classOf lit d (prop 17)).mp (types (prop 17) (by simp)))
  | roleTriple | rolePair | roleLast =>
    exact role ((classOf lit d (prop 31)).mp (types (prop 31) (by simp)))
  | distinct _ last _ _ _ => exact n ((classOf lit d _).mp (types _ last))
  | individual _ rep _ => exact n ((classOf lit d _).mp (types _ rep.member))

theorem noInstances (x : U M) : ¬ icext J x (cls 5) := ((empty lit _).mp rfl).2 x

private theorem typedEmpty : icext J (cls 5) ((J).iIri RDFS.rdfsClass) := isClass lit 5

theorem boolean : BooleanTables J where
  intersectionOf z s cs read := by
    rw [inter]
    cases sequences lit read with
    | nilList =>
      simpa [Ne.symm (clsNotNil (M := M) 15),Ne.symm (clsNotNil (M := M) 3),
        Ne.symm (clsNotNil (M := M) 18),Ne.symm (clsNotNil (M := M) 19)] using full lit z
    | universalCell cell rep _ =>
      simpa only [cell,cell.ne_head,cell.ne_tail,cell.ne_singleton,cell.ne_low 3 (by decide),or_true,or_false,and_true,
        and_false,rep.all,typed lit,universal lit,iff_true,true_and] using full lit z
    | emptyCell =>
      simpa +decide [Cell,clsNotNil,clsEq,typedEmpty lit,noInstances lit] using empty lit z
    | mixed =>
      simpa +decide [Cell,clsNotNil,clsEq,typed lit,typedEmpty lit,noInstances lit] using empty lit z
    | classTriple =>
      simpa +decide [Cell,clsNotNil,clsEq,typedClass lit 0,typedClass lit 1,typedEmpty lit,
        noInstances lit] using empty lit z
    | classPair =>
      simpa +decide [Cell,clsNotNil,clsEq,typedClass lit 1,typedEmpty lit,noInstances lit] using empty lit z
    | property h rep _ =>
      rcases h with rfl | rfl <;> simp +decide [clsEq,clsNotNil,Cell,rep.all,notClassTop lit]
    | dataKey =>
      apply iff_of_false _ (fun a => notClassData lit (a.2.1 _ List.mem_cons_self))
      simp +decide [clsEq,clsNotNil,Cell]
    | dataPair | dataTriple =>
      apply iff_of_false _ (fun a => notClassData lit (a.2.1 (prop 17) (by simp)))
      simp +decide [cls,nil,Cell]
    | roleTriple | rolePair | roleLast =>
      apply iff_of_false _ (fun a => notClassRole lit (a.2.1 (prop 31) (by simp)))
      simp +decide [cls,nil,Cell]
    | distinct h last _ _ _ =>
      apply iff_of_false _ (fun a => notClassNil lit (a.2.1 _ last))
      rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil,Cell]
    | individual h rep _ =>
      rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil,Cell,rep.all,notClassNil lit]
  datatypeIntersection _ _ _ read ne types _ :=
    (noData lit read ne (d := 3) (.inr rfl) types).elim
  unionOf z s cs read := by
    rw [union]
    cases sequences lit read with
    | nilList =>
      have nc : ¬ Cell (M := M) nil := fun h => h.ne_nil rfl
      simpa [nc,Ne.symm (clsNotNil (M := M) 3),Ne.symm (clsNotNil (M := M) 19)] using empty lit z
    | universalCell cell rep _ =>
      simpa only [cell,cell.ne_tail,cell.ne_nil,cell.ne_singleton,or_false,true_or,and_true,and_false,false_or,
        rep.all,rep.some,typed lit,universal lit,iff_true,true_and] using full lit z
    | emptyCell =>
      simpa +decide [Cell,clsEq,typedEmpty lit,noInstances lit] using empty lit z
    | mixed =>
      simpa +decide [clsNotNil,clsEq,typed lit,typedEmpty lit,universal lit] using full lit z
    | classTriple =>
      apply iff_of_false (by simp +decide [Cell,clsEq,clsNotNil])
      exact fun e => SeparatedClasses.absent lit z ⟨e.1,e.2.2⟩
    | classPair =>
      simpa +decide [Cell,clsNotNil,clsEq,typedClass lit 1,typedEmpty lit,noInstances lit]
        using SeparatedClasses.property_iff lit z
    | property h rep _ =>
      rcases h with rfl | rfl <;> simp +decide [clsEq,clsNotNil,Cell,rep.all,notClassTop lit]
    | dataKey =>
      apply iff_of_false _ (fun a => notClassData lit (a.2.1 _ List.mem_cons_self))
      simp +decide [clsEq,clsNotNil,Cell]
    | dataPair | dataTriple =>
      apply iff_of_false _ (fun a => notClassData lit (a.2.1 (prop 17) (by simp)))
      simp +decide [cls,nil,Cell]
    | roleTriple | rolePair | roleLast =>
      apply iff_of_false _ (fun a => notClassRole lit (a.2.1 (prop 31) (by simp)))
      simp +decide [cls,nil,Cell]
    | distinct h last _ _ _ =>
      apply iff_of_false _ (fun a => notClassNil lit (a.2.1 _ last))
      rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil,Cell]
    | individual h rep _ =>
      rcases h with rfl | rfl | rfl <;> simp +decide [clsEq,clsNotNil,Cell,rep.all,notClassNil lit]
  datatypeUnion _ _ _ read ne types _ :=
    (noData lit read ne (d := 3) (.inr rfl) types).elim
  complementOf := (Expanded.boolean lit).complementOf
  datatypeComplementOf := (Expanded.boolean lit).datatypeComplementOf
  oneOf := enumeration lit
  datatypeOneOf _ _ _ read ne types _ :=
    (noData lit read ne (d := 2) (.inl rfl) types).elim

#print axioms notClassData
#print axioms notClassRole
#print axioms boolean
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
