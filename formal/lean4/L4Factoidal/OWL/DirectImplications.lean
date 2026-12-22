/-
OWL 2 Direct Semantics, second edition, Tables 4–6, §§2.3.7–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Implications hold in one satisfying interpretation with a fixed
assignment of individuals. They apply also to compound expressions
containing anonymous individuals. A model can first choose a satisfying
assignment. This distinction matters when transferring consequences.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.DirectExpressionLaws

namespace L4Factoidal.OWL
open L4Factoidal.RDF Struct Struct.Structural

/-- Restrict the witnesses to a smaller finite index set, possibly
weakening the condition on each filler. No finiteness assumption on
the qualifying set or the surrounding domain is needed. -/
theorem Direct.AtLeast.weaken {δ : Type} {P Q : δ → Prop} {k n : Nat}
    (h : AtLeast n P) (le : k ≤ n) (sub : ∀ x, P x → Q x) : AtLeast k Q := by
  obtain ⟨f, inj, ok⟩ := h
  refine ⟨fun i => f (i.castLE le),fun i j eq => ?_,fun i => sub _ (ok _)⟩
  exact Fin.ext (congrArg (@Fin.val n) (inj _ _ eq))

/-- Two different fillers contradict an upper bound of one. -/
theorem Direct.AtLeast.unique {δ : Type} {P : δ → Prop} {a b : δ}
    (one : ¬ AtLeast 2 P) (ha : P a) (hb : P b) : a = b := by
  apply Classical.byContradiction
  intro diff
  apply one
  refine ⟨fun i => if i.val = 0 then a else b,?_,?_⟩
  · intro i j eq
    dsimp only at eq
    split at eq <;> split at eq <;> first | contradiction | exact (diff eq.symm).elim | omega
  · intro i
    dsimp only
    split <;> assumption

namespace DS
variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

/-- Sufficient implications between class expressions in an arbitrary
axiom set. Each constructor preserves membership at the same object.
The relation includes equivalence up to structural identity. -/
inductive Implies (O : Ontology) : ClassExpr → ClassExpr → Prop where
  | refl (a : ClassExpr) : Implies O a a
  | trans {a b c} : Implies O a b → Implies O b c → Implies O a c
  | identity {a b} : classId a = classId b → Implies O a b
  | sub {anns a b} : O (.subClassOf anns a b) → Implies O a b
  | equivalent {anns cs a b} :
      O (.equivalentClasses anns cs) → a ∈ cs → b ∈ cs → Implies O a b
  | conjunct {cs a} : a ∈ cs → Implies O (.intersection cs) a
  | notUnion {cs a} : a ∈ cs → Implies O (.complement (.union cs)) (.complement a)
  | doubleNeg (a : ClassExpr) : Implies O (.complement (.complement a)) a
  | notUpper {n p q} :
      Implies O (.complement (.maxCard n p q)) (.minCard (n+1) p q)
  | notLower {n p q} :
      Implies O (.complement (.minCard (n+1) p q)) (.maxCard n p q)
  | notDataUpper {n p q} :
      Implies O (.complement (.dataMaxCard n p q)) (.dataMinCard (n+1) p q)
  | notDataLower {n p q} :
      Implies O (.complement (.dataMinCard (n+1) p q)) (.dataMaxCard n p q)

variable {O : Ontology} {a b c : ClassExpr}

theorem Implies.preserves (h : Implies O a b) {I : Interpretation v Obj Data}
    (sat : I.Satisfies O) {x : Obj} (mem : I.expr a x) : I.expr b x := by
  induction h with
  | refl => exact mem
  | trans _ _ left right => exact right (left mem)
  | identity eq => rwa [← I.expr_congr eq]
  | sub given => exact sat _ given _ mem
  | equivalent given ha hb => exact (sat _ given _ ha _ hb x).mp mem
  | conjunct ha => rw [Interpretation.expr] at mem; exact mem _ ha
  | notUnion ha =>
    rw [Interpretation.expr, Interpretation.expr] at mem
    rw [Interpretation.expr]
    exact fun p => mem ⟨_,ha,p⟩
  | doubleNeg =>
    rw [Interpretation.expr,Interpretation.expr] at mem
    exact Classical.byContradiction mem
  | notUpper | notDataUpper =>
    rw [Interpretation.expr, Interpretation.expr] at mem
    rw [Interpretation.expr]
    exact Classical.byContradiction mem
  | notLower | notDataLower =>
    rw [Interpretation.expr, Interpretation.expr] at mem
    rw [Interpretation.expr]
    exact mem

namespace Interpretation
variable (I : Interpretation v Obj Data) {x y : Obj} {p : ObjPropExpr}

/-- A universal restriction applies to every successor independently
of which existential restrictions required that successor. -/
theorem along_all (all : I.expr (.allValuesFrom p c) x) (link : I.op p x y) :
    I.expr c y := by
  rw [expr] at all
  exact all _ link

/-- With at most one successor, every existential restriction along
the same property has to use this successor. -/
theorem along_unique (le : ¬ Direct.AtLeast 2 (I.op p x))
    (someC : I.expr (.someValuesFrom p c) x) (link : I.op p x y) : I.expr c y := by
  rw [expr] at someC
  obtain ⟨z, edge, mem⟩ := someC
  rwa [← Direct.AtLeast.unique le edge link]

end Interpretation

#print axioms Implies.preserves
#print axioms Interpretation.along_unique

end DS
end L4Factoidal.OWL
