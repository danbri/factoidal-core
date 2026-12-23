/-
OWL 2 Direct Semantics, both editions, Tables 3, 4, 7 and 10.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
OWL 2 Structural Specification §4.1, integer value spaces.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers

Every counted value must satisfy the qualifier and every range on the
property. The ontology may have other axioms, including keys, and the
individual may be anonymous. The bounds count values, independently
of the number of lexical forms denoting them.
-/
import L4Factoidal.OWL.DirectEditions
import L4Factoidal.OWL.DirectImplications
import L4Factoidal.OWL.NumericRangeBounds

namespace L4Factoidal.OWL.DS.DirectRangeBounds
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary Numeric

variable {V : Type} {D : DatatypeMap V} {v : Vocabulary D}
    {P : Ontology} {p : WfIri} {q : Option DataRange} {x : Individual}
    {a : List Annotation} {n k : Nat}

/-- Ranges that constrain every counted value in this assertion. -/
def Required (P : Ontology) (p : WfIri) (q : Option DataRange) (r : DataRange) : Prop :=
  r ∈ q ∨ ∃ anns, P (.dataPropertyRange anns p r)

def Allowed {Obj Data : Type} (I : Interpretation v Obj Data) (P : Ontology)
    (p : WfIri) (q : Option DataRange) (y : Data) : Prop :=
  ∀ r, Required P p q r → I.range r y

variable (demand : P (.classAssertion a (.dataMinCard n p q) x) ∨
    P (.classAssertion a (.dataExactCard n p q) x))
include demand

/-- Necessary condition for a model.
Says: either edition requires n distinct values in the joint range.
Does not say: the remaining axioms can be satisfied. -/
theorem necessary (sat : Satisfiable v P ∨ FirstEdition.Satisfiable v P) :
    ∃ (Obj Data : Type) (I : Interpretation v Obj Data),
      Direct.AtLeast n (Allowed I P p q) := by
  have extract (Obj Data : Type) (I : Interpretation v Obj Data)
      (h : I.Satisfies P ∨ FirstEdition.Satisfies I P) :
      Direct.AtLeast n (Allowed I P p q) := by
    have many : Direct.AtLeast n (I.dataFillers (I.individual x) p q) := by
      rcases demand with lower | exactCount
      · have atLeast : I.expr (.dataMinCard n p q) (I.individual x) :=
          h.elim (fun s => s _ lower) (fun s => s _ lower)
        rwa [Interpretation.expr] at atLeast
      · have both : I.expr (.dataExactCard n p q) (I.individual x) :=
          h.elim (fun s => s _ exactCount) (fun s => s _ exactCount)
        rw [Interpretation.expr] at both
        exact both.1
    apply many.weaken (Nat.le_refl n)
    rintro y ⟨edge,localRange⟩ r (qual | ⟨_,decl⟩)
    · exact localRange r qual
    · have globalRange : ∀ u w, I.dp p u w → I.range r w :=
        h.elim (fun s => s _ decl) (fun s => s _ decl)
      exact globalRange _ _ edge
  rcases sat with ⟨U,W,I,σ,h⟩ | ⟨U,W,I,σ,h⟩
  · exact ⟨U,W,I.reassign σ,extract _ _ _ (.inl h)⟩
  · exact ⟨U,W,I.reassign σ,extract _ _ _ (.inr h)⟩

/-- Inconsistency criterion.
Says: a finite upper bound on the intersection excludes any larger demand.
Does not say: the data domain or an individual range is finite. -/
theorem overflow (cap : ∀ (Obj Data : Type) (I : Interpretation v Obj Data),
    ¬ Direct.AtLeast (k+1) (Allowed I P p q)) (excess : k < n) :
    ¬ Satisfiable v P ∧ ¬ FirstEdition.Satisfiable v P := by
  apply not_or.mp
  intro sat
  obtain ⟨U,W,I,many⟩ := necessary demand sat
  exact cap U W I (many.weaken excess (fun _ h => h))

variable {e : RealValue → V} (laws : Agrees D e)
include laws

/-- Integer interval bound.
Says: different range declarations may supply the two endpoints.
Does not say: every integer between them is a qualifying value. -/
theorem integer_overflow {left right : WfIri} {lo hi : Int}
    (l : Required P p q (.datatype left)) (r : Required P p q (.datatype right))
    (lt : integerType left) (rt : integerType right)
    (low : ∀ z, inBounds left z → lo ≤ z) (high : ∀ z, inBounds right z → z ≤ hi)
    (excess : (hi - lo + 1).toNat < n) :
    ¬ Satisfiable v P ∧ ¬ FirstEdition.Satisfiable v P := by
  apply overflow demand _ excess
  intro U W I many
  have cover : IntegerCover I e (Allowed I P p q) lo hi :=
    laws.integer_cover I lt rt low high
      (fun _ h => by simpa only [Interpretation.range] using h _ l)
      (fun _ h => by simpa only [Interpretation.range] using h _ r)
  exact Nat.not_succ_le_self _ (cover.capacity many)

def byte : WfIri := ⟨xsd "byte",rfl⟩
def unsignedInt : WfIri := ⟨xsd "unsignedInt",rfl⟩

/-- WebOnt-I5.8-001, Direct Semantics.
Says: a byte range forbids a demand for 257 or more values.
Does not say: a smaller demand suffices for consistency. -/
theorem byte_overflow (b : Required P p q (.datatype byte)) (excess : 256 < n) :
    ¬ Satisfiable v P ∧ ¬ FirstEdition.Satisfiable v P := by
  apply integer_overflow (lo := -128) (hi := 127) demand laws b b
    (by decide) (by decide) _ _ (by rwa [show ((127 : Int) - -128 + 1).toNat = 256 by decide])
  all_goals intro z hz; simp +decide [inBounds] at hz; omega

/-- WebOnt-I5.8-003, Direct Semantics.
Says: the two ranges together exclude demands for 129 or more values.
Does not say: either range alone excludes 129 values. -/
theorem byte_unsignedInt_overflow (b : Required P p q (.datatype byte))
    (u : Required P p q (.datatype unsignedInt)) (excess : 128 < n) :
    ¬ Satisfiable v P ∧ ¬ FirstEdition.Satisfiable v P := by
  apply integer_overflow (lo := 0) (hi := 127) demand laws u b
    (by decide) (by decide) _ _ excess
  all_goals intro z hz; simp +decide [inBounds] at hz; omega

/-! ## Attaining the upper bound -/

omit demand

/-- A single exact count and two range declarations. When the
types coincide the axiom set contains only one range declaration. -/
def bare (x : Individual) (p left right : WfIri) (n : Nat) : Ontology := fun ax =>
  ax = .classAssertion [] (.dataExactCard n p none) x ∨
  ax = .dataPropertyRange [] p (.datatype left) ∨
  ax = .dataPropertyRange [] p (.datatype right)

private def witness (v : Vocabulary D) (ordinary : p ≠ bottomData)
    (row : Fin n → V) : Interpretation v Unit (Option V) where
  objNonempty := ⟨()⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c _ := c = thing
  obj r _ _ := r = topObject
  dp d _ y := d = topData ∨ (d = p ∧ ∃ i, some (row i) = y)
  named _ := ()
  anonymous _ := ()
  datatype d y := d = rdfsLiteral ∨ ∃ a, D.space d a ∧ some a = y
  isNamed _ := True
  thing _ := rfl
  nothing _ := by decide
  topObject _ _ := rfl
  bottomObject _ _ := by decide
  topData _ _ := .inl rfl
  bottomData _ _ := fun h => h.elim (by decide) (fun b => ordinary b.1.symm)
  literalTop _ := .inl rfl
  agrees _ ht _ := or_iff_right (fun eq => D.excludesLiteral (eq ▸ ht))
  named_mem _ _ := trivial

variable (v : Vocabulary D) (x : Individual) (p : WfIri) (n : Nat)
    (ordinary : p ≠ topData ∧ p ≠ bottomData)
include ordinary

/-- Model construction.
Says: an interval contained in both ranges supplies n distinct successors.
Does not say: this model satisfies additional assertions about the property. -/
theorem realise {left right : WfIri} {lo : Int}
    (lt : integerType left) (rt : integerType right)
    (inside : ∀ z : Int, lo ≤ z → z < lo + n → inBounds left z ∧ inBounds right z) :
    Satisfiable v (bare x p left right n) ∧ FirstEdition.Satisfiable v (bare x p left right n) := by
  let row := fun i : Fin n => e (RealValue.ofRat ↑(lo + i.val))
  let I := witness v ordinary.2 row
  have values (u : Unit) (y : Option V) : I.dp p u y ↔ ∃ i, some (row i) = y :=
    ⟨fun h => h.elim (fun top => (ordinary.1 top).elim) And.right,fun h => .inr ⟨rfl,h⟩⟩
  have sat : I.Satisfies (bare x p left right n) := by
    rintro _ (rfl | rfl | rfl)
    · rw [Interpretation.holds,Interpretation.expr]
      refine ⟨⟨fun i => some (row i),?_,fun i =>
        ⟨(values _ _).mpr ⟨i,rfl⟩,by simp⟩⟩,
        Direct.not_atLeast_succ (fun i => some (row i)) (fun _ h => (values _ _).mp h.1)⟩
      intro i j eq
      have same : lo + (i.val : Int) = lo + j.val := (laws.embed_int I).mp eq
      exact Fin.ext (by omega)
    · intro u y edge
      obtain ⟨i,rfl⟩ := (values _ _).mp edge
      rw [Interpretation.range]
      exact (laws.integer_datatype_iff I lt _).mpr
        ⟨lo + i.val,(inside _ (by omega) (by omega)).1,rfl⟩
    · intro u y edge
      obtain ⟨i,rfl⟩ := (values _ _).mp edge
      rw [Interpretation.range]
      exact (laws.integer_datatype_iff I rt _).mpr
        ⟨lo + i.val,(inside _ (by omega) (by omega)).2,rfl⟩
  have free : FirstEdition.KeyFree (bare x p left right n) := by
    intro _ _ _ _ h
    simp [bare] at h
  exact ⟨⟨_,_,I,I.satisfies_model sat⟩,
    ⟨_,_,I,(FirstEdition.keyFree_model I free).mpr (I.satisfies_model sat)⟩⟩

/-- Exact criterion for an ordinary property in a bare ontology.
Says: the sole numerical condition in either edition is the interval size.
Does not say: either individual range must be bounded on both sides. -/
theorem bare_iff {left right : WfIri} {lo hi : Int}
    (lt : integerType left) (rt : integerType right)
    (low : ∀ z, inBounds left z → lo ≤ z) (high : ∀ z, inBounds right z → z ≤ hi)
    (inside : ∀ z : Int, lo ≤ z → z ≤ hi → inBounds left z ∧ inBounds right z) :
    (Satisfiable v (bare x p left right n) ↔ n ≤ (hi - lo + 1).toNat) ∧
    (FirstEdition.Satisfiable v (bare x p left right n) ↔ n ≤ (hi - lo + 1).toNat) := by
  have over (h : (hi - lo + 1).toNat < n) :
      ¬ Satisfiable v (bare x p left right n) ∧ ¬ FirstEdition.Satisfiable v (bare x p left right n) :=
    integer_overflow (a := []) (q := none) (p := p) (x := x) (.inr (.inl rfl)) laws
      (.inr ⟨[],.inr (.inl rfl)⟩) (.inr ⟨[],.inr (.inr rfl)⟩) lt rt low high h
  have fit (h : n ≤ (hi - lo + 1).toNat) :=
    realise laws v x p n ordinary (lo := lo) lt rt (fun z a b => inside z a (by omega))
  exact ⟨⟨fun s => Nat.le_of_not_gt (fun h => (over h).1 s),fun h => (fit h).1⟩,
    ⟨fun s => Nat.le_of_not_gt (fun h => (over h).2 s),fun h => (fit h).2⟩⟩

/-- Sharpness for WebOnt-I5.8-001.
Says: the byte range permits exactly the demands from zero to 256.
Does not say: a data property must use every available value. -/
theorem byte_iff :
    (Satisfiable v (bare x p byte byte n) ↔ n ≤ 256) ∧
    (FirstEdition.Satisfiable v (bare x p byte byte n) ↔ n ≤ 256) := by
  rw [← show ((127 : Int) - -128 + 1).toNat = 256 by decide]
  apply bare_iff laws v x p n ordinary (by decide) (by decide)
  all_goals intro z; simp +decide [inBounds] <;> omega

/-- Sharpness for WebOnt-I5.8-003.
Says: the unsignedInt and byte ranges permit exactly zero to 128 values.
Does not say: XSD unsignedByte has only 128 values. -/
theorem byte_unsignedInt_iff :
    (Satisfiable v (bare x p unsignedInt byte n) ↔ n ≤ 128) ∧
    (FirstEdition.Satisfiable v (bare x p unsignedInt byte n) ↔ n ≤ 128) := by
  apply bare_iff (lo := 0) (hi := 127) laws v x p n ordinary (by decide) (by decide)
  all_goals intro z; simp +decide [inBounds] <;> omega

#print axioms necessary
#print axioms overflow
#print axioms integer_overflow
#print axioms byte_overflow
#print axioms byte_unsignedInt_overflow
#print axioms realise
#print axioms bare_iff
#print axioms byte_iff
#print axioms byte_unsignedInt_iff
end L4Factoidal.OWL.DS.DirectRangeBounds
