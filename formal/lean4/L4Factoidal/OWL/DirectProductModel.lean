/-
An explicit family of models for the cardinality diagram in OWL 2
Direct Semantics. The object domain consists of a point, rows and
cells. A cell has one row and every row has the same number of cells.
The data domain may be infinite. No numerical search bound is needed.
-/
import L4Factoidal.OWL.DirectProductCardinality

namespace L4Factoidal.OWL.DS.ProductCardinality
open L4Factoidal.RDF

private inductive Node (n m : Nat) where
  | root
  | row (i : Fin n)
  | cell (i : Fin n) (j : Fin m)

namespace Node
variable {n m : Nat}

private def Row (x : Node n m) : Prop := ∃ i, row i = x
private def Cell (x : Node n m) : Prop := ∃ i j, cell i j = x
private def inRow (x y : Node n m) : Prop := ∃ i j, cell i j = x ∧ row i = y

private theorem rows : Direct.Exact n (@Row n m) :=
  .of_index row (fun _ _ => row.inj) (fun _ => Iff.rfl)

private theorem functional (x y z : Node n m) (a : inRow x y) (b : inRow x z) : y = z := by
  obtain ⟨i,j,rfl,rfl⟩ := a
  obtain ⟨u,v,e,rfl⟩ := b
  exact congrArg row (cell.inj e).1.symm

private theorem source (x : Node n m) : Cell x ↔ ∃ y, inRow x y ∧ Row y := by
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨row i, ⟨i,j,rfl,rfl⟩, i,rfl⟩
  · rintro ⟨_,⟨i,j,e,_⟩,_⟩
    exact ⟨i,j,e⟩

private theorem fibre (y : Node n m) (mem : Row y) :
    Direct.Exact m (fun x => inRow x y) := by
  obtain ⟨i,rfl⟩ := mem
  apply Direct.Exact.of_index (cell i) (fun _ _ e => (cell.inj e).2)
  intro x
  constructor
  · rintro ⟨u,v,h,e⟩
    cases row.inj e
    exact ⟨v,h⟩
  · rintro ⟨j,rfl⟩
    exact ⟨i,j,rfl,rfl⟩

private theorem cells : Direct.Exact (n*m) (@Cell n m) :=
  .fibres inRow rows functional fibre source

/-- The reverse implication of the cardinality equivalence uses
positivity. Objects outside the target class have zero predecessors. -/
private theorem target {k : Nat} (pos : 0 < k) {r : Node n m → Node n m → Prop}
    {P : Node n m → Prop} (range : ∀ x y, r x y → P y)
    (size : ∀ y, P y → Direct.Exact k (fun x => r x y)) (y : Node n m) :
    P y ↔ Direct.Exact k (fun x => r x y) := by
  refine ⟨size y, ?_⟩
  rintro ⟨⟨f,_,ok⟩,_⟩
  exact range _ _ (ok ⟨0,pos⟩)

/-- All rows point to the root, and all cells also point to the root
by a separate property. The same argument covers both projections. -/
private theorem to_root {k : Nat} {P : Node n m → Prop} (pos : 0 < k)
    (size : Direct.Exact k P) :
    (∀ x (y z : Node n m), P x ∧ y = root → P x ∧ z = root → y = z) ∧
    (∀ x (y : Node n m), P x ∧ y = root ↔ P x ∧ y = root) ∧
    (∀ x (y : Node n m), P x ∧ y = root → P x) ∧
    (∀ x (y : Node n m), P x ∧ y = root → y = root) ∧
    (∀ x, P x ↔ ∃ y : Node n m, (P x ∧ y = root) ∧ y = root) ∧
    (∀ y : Node n m, y = root ↔ Direct.Exact k (fun x => P x ∧ y = root)) := by
  refine ⟨fun _ _ _ a b => a.2.trans b.2.symm,fun _ _ => Iff.rfl,
    fun _ _ e => e.1,fun _ _ e => e.2,fun x => ?_,?_⟩
  · exact ⟨fun h => ⟨root,⟨h,rfl⟩,rfl⟩,fun ⟨_,h,_⟩ => h.1⟩
  · apply target (r := fun x y => P x ∧ y = root) pos (fun _ _ e => e.2)
    rintro _ rfl
    simpa using size

end Node

namespace Diagram

private inductive Region where
  | all | empty | base | row | cell
  deriving DecidableEq

private inductive Relation where
  | all | empty | first | firstInv | second | secondInv | direct | directInv
  deriving DecidableEq

private def region (t : Diagram) (c : WfIri) : Region :=
  if c = thing then .all else if c = nothing then .empty
  else if c = t.root then .base else if c = t.rows then .row
  else if c = t.cells then .cell else .empty

private def relation (t : Diagram) (p : WfIri) : Relation :=
  if p = topObject then .all else if p = bottomObject then .empty
  else if p = t.first.forward then .first else if p = t.first.backward then .firstInv
  else if p = t.second.forward then .second else if p = t.second.backward then .secondInv
  else if p = t.direct.forward then .direct else if p = t.direct.backward then .directInv
  else .empty

/-- Independent class and property names within each sort permit the
following interpretation. No separation across sorts is required. -/
def Separate (t : Diagram) : Prop :=
  region t t.root = .base ∧ region t t.rows = .row ∧ region t t.cells = .cell ∧
  relation t t.first.forward = .first ∧ relation t t.first.backward = .firstInv ∧
  relation t t.second.forward = .second ∧ relation t t.second.backward = .secondInv ∧
  relation t t.direct.forward = .direct ∧ relation t t.direct.backward = .directInv

instance (t : Diagram) : Decidable (Separate t) := by unfold Separate; infer_instance

private def regionSet {n m : Nat} : Region → Node n m → Prop
  | .all, _ => True
  | .empty, _ => False
  | .base, x => x = .root
  | .row, x => x.Row
  | .cell, x => x.Cell

private def relationSet {n m : Nat} : Relation → Node n m → Node n m → Prop
  | .all => fun _ _ => True
  | .empty => fun _ _ => False
  | .first => fun x y => x.Row ∧ y = .root
  | .firstInv => fun y x => x.Row ∧ y = .root
  | .second => Node.inRow
  | .secondInv => fun y x => Node.inRow x y
  | .direct => fun x y => x.Cell ∧ y = .root
  | .directInv => fun y x => x.Cell ∧ y = .root

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D)

private def model (t : Diagram) :
    Interpretation v (Node t.first.count t.second.count) (Option V) where
  objNonempty := ⟨.root⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c := regionSet (region t c)
  obj p := relationSet (relation t p)
  dp p _ _ := p = topData
  named _ := .root
  anonymous _ := .root
  datatype d y := d = rdfsLiteral ∨ ∃ a, D.space d a ∧ some a = y
  isNamed _ := True
  thing _ := by simp [region,regionSet]
  nothing _ := by simp [region,regionSet, show nothing ≠ thing by decide]
  topObject _ _ := by simp [relation,relationSet]
  bottomObject _ _ := by simp [relation,relationSet, show bottomObject ≠ topObject by decide]
  topData _ _ := rfl
  bottomData _ _ := by decide
  literalTop _ := .inl rfl
  agrees _ ht _ := or_iff_right (fun eq => D.excludesLiteral (eq ▸ ht))
  named_mem _ _ := trivial

/-- Construct a model for arbitrary positive factors. The index types
occur only in the proof, so no executable array of cells is required. -/
theorem realize {t : Diagram} (sep : t.Separate)
    (hn : 0 < t.first.count) (hm : 0 < t.second.count)
    (eq : t.first.count * t.second.count = t.direct.count) :
    ∃ (Obj Data : Type) (I : Interpretation v Obj Data),
      t.Realized I ∧ ∃ x y : Obj, x ≠ y := by
  refine ⟨_,_,model v t,?_,.root,.row ⟨0,hn⟩,by intro e; cases e⟩
  obtain ⟨a,b,c,p,pi,q,qi,r,ri⟩ := sep
  simp only [Realized, Link.Realized, model]
  rw [a,b,c,p,pi,q,qi,r,ri]
  refine ⟨fun _ => Iff.rfl, Node.to_root hn Node.rows, ?_, ?_⟩
  · refine ⟨Node.functional, fun _ _ => Iff.rfl,?_,?_,Node.source,?_⟩
    · rintro _ _ ⟨i,j,h,_⟩
      exact ⟨i,j,h⟩
    · rintro _ _ ⟨i,_,_,h⟩
      exact ⟨i,h⟩
    · exact Node.target (r := Node.inRow) hm
        (fun _ _ ⟨i,_,_,h⟩ => ⟨i,h⟩) Node.fibre
  · rw [← eq]
    exact Node.to_root (Nat.mul_pos hn hm) Node.cells

#print axioms realize

end Diagram
end L4Factoidal.OWL.DS.ProductCardinality
