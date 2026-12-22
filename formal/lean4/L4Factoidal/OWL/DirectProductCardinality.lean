/-
OWL 2 Direct Semantics, Tables 4, 5 and 6, second edition (2012).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Cardinalities of classes linked by functional object properties.
Only the fibres and the class indexing them must be finite. The
interpretation may have other objects and may identify individuals.
-/
import L4Factoidal.OWL.DirectDisjointBounds
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL
open L4Factoidal.RDF Struct

namespace Direct

/-- The two bounds of ObjectExactCardinality. -/
def Exact {α : Type} (n : Nat) (P : α → Prop) : Prop := AtLeast n P ∧ ¬ AtLeast (n+1) P

namespace Exact
variable {α β : Type} {n m : Nat} {P Q : α → Prop}

theorem of_index (f : Fin n → α) (inj : ∀ i j, f i = f j → i = j)
    (onto : ∀ x, P x ↔ ∃ i, f i = x) : Exact n P :=
  ⟨⟨f,inj,fun i => (onto _).mpr ⟨i,rfl⟩⟩, not_atLeast_succ f (fun x => (onto x).mp)⟩

theorem singleton (a : α) : Exact 1 (fun x => x = a) :=
  of_index (fun _ => a) (fun i j _ => Subsingleton.elim i j)
    (fun _ => ⟨fun e => ⟨0,e.symm⟩, fun ⟨_,e⟩ => e.symm⟩)

/-- Any injective witness for the lower bound must exhaust the set.
The enumeration is local to the proof. -/
theorem enumeration (h : Exact n P) :
    ∃ xs : List α, xs.Nodup ∧ xs.length = n ∧ ∀ x, x ∈ xs ↔ P x := by
  obtain ⟨⟨f,inj,mem⟩,bound⟩ := h
  refine ⟨List.ofFn f, ?_, List.length_ofFn, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    simp only [List.getElem_ofFn] at eq
    exact Nat.ne_of_lt lt (congrArg Fin.val (inj _ _ eq))
  · intro x
    rw [List.mem_ofFn]
    refine ⟨fun ⟨i,eq⟩ => eq ▸ mem i, ?_⟩
    intro px
    apply Classical.byContradiction
    intro absent
    have extra := hAdd f inj mem px absent
    exact bound extra
where
  hAdd (f : Fin n → α) (inj : ∀ i j, f i = f j → i = j) (mem : ∀ i, P (f i))
      {x : α} (px : P x) (absent : ¬ ∃ i, f i = x) : AtLeast (n+1) P := by
    refine ⟨Fin.cases x f, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cases_zero, Fin.cases_succ]
      · exact fun _ => True.intro
      · exact fun e => (absent ⟨_,e.symm⟩).elim
      · exact fun e => (absent ⟨_,e⟩).elim
      · exact fun e => congrArg Fin.succ (inj _ _ e)
    · intro i
      cases i using Fin.cases
      · exact px
      · exact mem _

theorem unique (h : Exact n P) (g : Exact m P) : n = m := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun gt => g.2 (h.1.weaken gt fun _ p => p)
  · exact Nat.le_of_not_gt fun gt => h.2 (g.1.weaken gt fun _ p => p)

theorem union (h : Exact n P) (g : Exact m Q) (apart : ∀ x, P x → Q x → False) :
    Exact (n+m) (fun x => P x ∨ Q x) := by
  refine ⟨h.1.add_of_disjoint g.1 apart, ?_⟩
  obtain ⟨xs,_,hl,hx⟩ := h.enumeration
  obtain ⟨ys,_,gl,hy⟩ := g.enumeration
  intro extra
  have le := atLeast_le_length (xs ++ ys) (fun x hit =>
    List.mem_append.mpr (Or.imp (hx x).mpr (hy x).mpr hit)) extra
  rw [List.length_append,hl,gl] at le
  exact Nat.lt_irrefl _ le

private theorem sum_list (r : β → α → Prop) (is : List α) (nd : is.Nodup)
    (fn : ∀ b i j, r b i → r b j → i = j) (size : ∀ i ∈ is, Exact m (fun b => r b i)) :
    Exact (is.length * m) (fun b => ∃ i ∈ is, r b i) := by
  induction is with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    exact of_index Fin.elim0 (fun i => Fin.elim0 i) (fun _ => by simp)
  | cons i is ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp size
    have apart : ∀ b, (∃ j ∈ is, r b j) → r b i → False := by
      rintro b ⟨j,hj,e⟩ hi
      exact fresh (fn b j i e hi ▸ hj)
    simpa only [List.length_cons,Nat.succ_mul,List.mem_cons,or_and_right,exists_or,
      exists_eq_left,or_comm] using (ih nd tail).union head apart

/-- The preimages of distinct targets under a functional relation are
disjoint. Every member of the source class lies in exactly one fibre. -/
theorem fibres {S : β → Prop} (r : β → α → Prop) (targets : Exact n P)
    (fn : ∀ b i j, r b i → r b j → i = j)
    (size : ∀ i, P i → Exact m (fun b => r b i))
    (src : ∀ b, S b ↔ ∃ i, r b i ∧ P i) : Exact (n*m) S := by
  obtain ⟨is,nd,len,mem⟩ := targets.enumeration
  have count := sum_list r is nd fn (fun i hi => size i ((mem i).mp hi))
  have eq : (fun b => ∃ i ∈ is, r b i) = S := by
    funext b
    apply propext
    simp only [src b,mem,and_comm]
  rwa [eq,len] at count

end Exact
end Direct

namespace DS.ProductCardinality

/-- One map and its named inverse with a fixed fibre size. -/
structure Link where
  forward : WfIri
  backward : WfIri
  count : Nat

/-- The two-step route and the direct route have the same source and
the same singleton target. The classes need not be pairwise disjoint. -/
structure Diagram where
  point : WfIri
  root : WfIri
  rows : WfIri
  cells : WfIri
  first : Link
  second : Link
  direct : Link

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)

/-- FunctionalObjectProperty, InverseObjectProperties, domain, range,
and two equivalences using ObjectSomeValuesFrom and unqualified
ObjectExactCardinality respectively. -/
def Link.Realized (l : Link) (source target : WfIri) : Prop :=
  (∀ x y z, I.obj l.forward x y → I.obj l.forward x z → y = z) ∧
  (∀ x y, I.obj l.forward x y ↔ I.obj l.backward y x) ∧
  (∀ x y, I.obj l.forward x y → I.cls source x) ∧
  (∀ x y, I.obj l.forward x y → I.cls target y) ∧
  (∀ x, I.cls source x ↔ ∃ y, I.obj l.forward x y ∧ I.cls target y) ∧
  (∀ y, I.cls target y ↔ Direct.Exact l.count (I.obj l.backward y))

def Diagram.Realized (t : Diagram) : Prop :=
  (∀ x, I.cls t.root x ↔ x = I.named t.point) ∧
  t.first.Realized I t.rows t.root ∧ t.second.Realized I t.cells t.rows ∧
  t.direct.Realized I t.cells t.root

theorem Link.count_source {l : Link} {a b : WfIri} {n : Nat}
    (h : l.Realized I a b) (size : Direct.Exact n (I.cls b)) :
    Direct.Exact (n * l.count) (I.cls a) := by
  obtain ⟨fn,inv,_,_,src,card⟩ := h
  apply Direct.Exact.fibres (I.obj l.forward) size fn _ src
  intro y hy
  have eq : (fun x => I.obj l.forward x y) = I.obj l.backward y :=
    funext fun x => propext (inv x y)
  rw [eq]
  exact (card y).mp hy

/-- In any satisfying interpretation the number of cells computed via
rows must equal the number counted at the root. -/
theorem Diagram.product {t : Diagram} (h : t.Realized I) :
    t.first.count * t.second.count = t.direct.count := by
  obtain ⟨root,first,second,direct⟩ := h
  have one : Direct.Exact 1 (I.cls t.root) := by
    rw [show I.cls t.root = (fun x => x = I.named t.point) from
      funext fun x => propext (root x)]
    exact .singleton _
  have rows := Link.count_source I first one
  have cells := Link.count_source I direct one
  rw [Nat.one_mul] at rows cells
  exact (Link.count_source I second rows).unique cells

#print axioms Diagram.product

end DS.ProductCardinality
end L4Factoidal.OWL
