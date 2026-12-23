/-
SPARQL 1.1 Query §§5.1.1, 18.3–18.6 and the 22 December 2026
SPARQL 1.2 draft. A fragment on a single supplied scoping graph.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#sparqlAlgebra
https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#sparqlAlgebra

Use ordinary triple patterns, simple matching and fixed condition
outcomes in the query context. The scoping graph is supplied once,
with its scope relative to the dataset fixed outside this fragment.
The solution mappings and the BGP instance mappings are separate.
-/
import L4Factoidal.SPARQL.BgpExistence
import L4Factoidal.SPARQL.LeftJoinLaws
import L4Factoidal.SPARQL.MinusSpec
import L4Factoidal.RDF.Spec11

namespace L4Factoidal.SPARQL.GraphAlgebra
open L4Factoidal.RDF BagSpec BgpSpec BgpSpec.Semantics

/-- The 2008 Diff formula can be studied on supplied bags separately.
The expression language here includes MINUS and uses later RDF terms. -/
inductive Edition where
  | rec11
  | wd12

def Edition.diff : Edition → DiffText
  | .rec11 => .rec11
  | .wd12 => .wd12

inductive Binary where
  | join
  | union
  | minus
  | leftJoin (f : Condition)

def Binary.Rel (ed : Edition) : Binary → Bag → Bag → Bag → Prop
  | .join => Join
  | .union => BagSpec.Union
  | .minus => Minus
  | .leftJoin f => LeftJoin ed.diff f

inductive Expression where
  | bgp (ps : PatternSet)
  | filter (f : Condition) (input : Expression)
  | combine (op : Binary) (left right : Expression)

/-- A finite bound suffices. Neither the graph nor a BGP stores this
enumeration, and there is no limit on the size of a bound. -/
def Expression.Finite : Expression → Prop
  | .bgp ps => ∃ xs : List Pattern, ∀ p ∈ ps, p ∈ xs
  | .filter _ input => input.Finite
  | .combine _ l r => l.Finite ∧ r.Finite

def Expression.UsesBlank (b : BNodeId) : Expression → Prop
  | .bgp ps => ∃ p ∈ ps, p.usesBlank b
  | .filter _ input => input.UsesBlank b
  | .combine _ l r => l.UsesBlank b ∨ r.UsesBlank b

/-- §5.1.1 condition for labels that survive translation from the
query. Separate occurrences inside a single BGP can share a label.
Conditions here are already interpreted, with no syntax to inspect. -/
def Expression.SeparateLabels : Expression → Prop
  | .bgp _ => True
  | .filter _ input => input.SeparateLabels
  | .combine _ l r => l.SeparateLabels ∧ r.SeparateLabels ∧
      ∀ b, l.UsesBlank b → ¬ r.UsesBlank b

private def slot11 : Slot → Prop
  | .literal l => Spec11.Term11 (.literal l)
  | _ => True

/-- Triple patterns over the shared RDF 1.1 alphabet. -/
def Expression.Terms11 : Expression → Prop
  | .bgp ps => ∀ p ∈ ps, slot11 p.s ∧ slot11 p.o
  | .filter _ input => input.Terms11
  | .combine _ l r => l.Terms11 ∧ r.Terms11

/-- The relation applies to algebra expressions. A separate judgement
below adds the preconditions on the input terms and source labels. -/
def Eval (ed : Edition) (g : GraphDen) : Expression → Bag → Prop
  | .bgp ps, a => Answers ps g a
  | .filter f input, a => ∃ b, Eval ed g input b ∧ Filter f b a
  | .combine op l r, a =>
      ∃ b c, Eval ed g l b ∧ Eval ed g r c ∧ op.Rel ed b c a

/-- In 1.1 the BGP relation counts distinct RDF instance mappings.
The draft (§§18.3.2.2 and 18.4.1) instead matches after the replacement
of every blank label with a fresh variable. Its multiplicities on these
extended mappings are zero or one by Answers.blank_free. -/
def Admissible (ed : Edition) (g : GraphDen) (e : Expression) : Prop :=
  e.Finite ∧ e.SeparateLabels ∧
    (ed = .rec11 → e.Terms11 ∧ ∀ t ∈ g, Spec11.Term11 t.o) ∧
    (ed = .wd12 → ∀ b, ¬ e.UsesBlank b)

variable {ed : Edition} {g : GraphDen} {e : Expression} {op : Binary}
    {a b c d : Bag}

theorem Binary.Rel.unique (h : op.Rel ed a b c) (k : op.Rel ed a b d) : c = d := by
  cases op with
  | join => exact Join.unique h k
  | union => exact BagSpec.Union.unique h k
  | minus => exact Minus.unique h k
  | leftJoin => exact LeftJoin.unique h k

theorem Binary.exists_result (ed : Edition) (op : Binary) (a b : Bag) :
    ∃ c, op.Rel ed a b c := by
  cases op with
  | join => exact Join.exists_result a b
  | union => exact BagSpec.Union.exists_result a b
  | minus => exact Minus.exists_result a b
  | leftJoin f => exact LeftJoin.exists_result ed.diff f a b

theorem Eval.unique (h : Eval ed g e a) (k : Eval ed g e b) : a = b := by
  induction e generalizing a b with
  | bgp => exact Answers.unique h k
  | filter _ _ ih =>
    obtain ⟨_,p,q⟩ := h
    obtain ⟨_,r,s⟩ := k
    cases ih p r
    exact q.unique s
  | combine _ _ _ i j =>
    obtain ⟨_,_,p,q,w⟩ := h
    obtain ⟨_,_,r,s,v⟩ := k
    cases i p r
    cases j q s
    exact w.unique v

theorem Eval.exists_result (ed : Edition) (finite : e.Finite)
    (hg : ∃ ts : List Triple, ∀ t ∈ g, t ∈ ts) : ∃ a, Eval ed g e a := by
  induction e with
  | bgp => exact Answers.exists_result finite hg
  | filter f _ ih =>
    obtain ⟨a,h⟩ := ih finite
    obtain ⟨b,k⟩ := Filter.exists_result f a
    exact ⟨b,a,h,k⟩
  | combine op _ _ i j =>
    obtain ⟨a,h⟩ := i finite.1
    obtain ⟨b,k⟩ := j finite.2
    obtain ⟨c,r⟩ := op.exists_result ed a b
    exact ⟨c,a,b,h,k,r⟩

/-- No binding can come from a term outside the scoping graph.
Expressions such as BIND which can introduce terms are outside this
fragment. This property has no finiteness premise on the graph. -/
def FromGraph (g : GraphDen) (a : Bag) : Prop :=
  ∀ μ, 0 < a.card μ → ∀ v t, μ.value v = some t →
    ∃ q ∈ g, t = q.s.toTerm ∨ t = .iri q.p ∨ t = q.o

namespace FromGraph

theorem of_subset (h : FromGraph g a) (sub : ∀ m, 0 < b.card m → 0 < a.card m) :
    FromGraph g b := fun m hm => h m (sub m hm)

theorem join (ha : FromGraph g a) (hb : FromGraph g b) (j : Join a b c) : FromGraph g c := by
  intro m hm v t eq
  obtain ⟨x,y,hx,hy,_,merged⟩ := (j.card_pos_iff m).mp hm
  exact ((merged v t).mp eq).elim (ha x hx v t) (hb y hy v t)

theorem union (ha : FromGraph g a) (hb : FromGraph g b) (u : BagSpec.Union a b c) :
    FromGraph g c := by
  intro m hm
  rw [u m] at hm
  by_cases pos : 0 < a.card m
  · exact ha m pos
  · exact hb m (by omega)

theorem filter (h : FromGraph g a) {f : Condition} (p : Filter f a b) : FromGraph g b := by
  apply h.of_subset
  intro m pos
  rw [p m] at pos
  split at pos
  · exact pos
  · contradiction

theorem combine (ha : FromGraph g a) (hb : FromGraph g b) (p : op.Rel ed a b c) :
    FromGraph g c := by
  cases op with
  | join => exact ha.join hb p
  | union => exact ha.union hb p
  | minus =>
    apply ha.of_subset
    intro m pos
    change Minus a b c at p
    by_cases out : Excluded b m
    · rw [(p m).1 out] at pos
      contradiction
    · rwa [← (p m).2 out]
  | leftJoin f =>
    change LeftJoin ed.diff f a b c at p
    obtain ⟨_,_,_,j,k,d,u⟩ := p
    refine ((ha.join hb j).filter k).union (ha.of_subset ?_) u
    intro m pos
    by_cases keep : Retained ed.diff f b m
    · rwa [← (d m).1 keep]
    · rw [(d m).2 keep] at pos
      contradiction
end FromGraph

theorem Eval.fromGraph (h : Eval ed g e a) : FromGraph g a := by
  induction e generalizing a with
  | bgp ps =>
    intro m pos v t eq
    obtain ⟨σ,w⟩ := (Answers.card_pos_iff (ps := ps) (g := g) h m).mp pos
    exact w.var_occurs eq
  | filter _ _ ih =>
    obtain ⟨_,p,q⟩ := h
    exact (ih p).filter q
  | combine _ _ _ i j =>
    obtain ⟨_,_,p,q,w⟩ := h
    exact (i p).combine (j q) w

theorem Eval.terms11 (h : Eval .rec11 g e a) (ok : Admissible .rec11 g e)
    {m : Mapping} (pos : 0 < a.card m) {v : String} {t : Term} (eq : m.value v = some t) :
    Spec11.Term11 t := by
  obtain ⟨q,hq,rfl | rfl | rfl⟩ := h.fromGraph m pos v t eq
  · cases q.s <;> trivial
  · trivial
  · exact (ok.2.2.1 rfl).2 q hq

/-- Only errors at LeftJoin conditions can distinguish these algebra
formulas for fixed EBVs. Conditions at Filter may still be partial. -/
def Binary.Defined : Binary → Prop
  | .leftJoin f => ∀ m, f m ≠ none
  | _ => True

def Expression.DefinedOptionals : Expression → Prop
  | .bgp _ => True
  | .filter _ p => p.DefinedOptionals
  | .combine op l r => op.Defined ∧ l.DefinedOptionals ∧ r.DefinedOptionals

theorem Binary.Rel.agree (ok : op.Defined) :
    op.Rel .rec11 a b c ↔ op.Rel .wd12 a b c := by
  cases op with
  | join | union | minus => exact Iff.rfl
  | leftJoin f =>
    have agrees {r : Bag} (h : LeftJoin .wd12 f a b r) : LeftJoin .rec11 f a b r := by
      apply h.rec11_iff.mpr
      rintro _ _ ⟨_,_,_,z,_,err⟩
      exact ok z err
    refine ⟨fun old => ?_,fun draft => agrees draft⟩
    obtain ⟨r,draft⟩ := LeftJoin.exists_result .wd12 f a b
    have eq : r = c := (agrees draft).unique old
    exact eq ▸ draft

theorem Eval.agree (ok : e.DefinedOptionals) :
    Eval .rec11 g e a ↔ Eval .wd12 g e a := by
  induction e generalizing a with
  | bgp => exact Iff.rfl
  | filter _ _ ih =>
    simp only [Eval,ih ok]
  | combine op _ _ i j =>
    simp only [Eval,i ok.2.1,j ok.2.2,Binary.Rel.agree ok.1]

/-- The graph is compared as a set within its fixed blank node scope. -/
theorem Eval.graph_congr {g' : GraphDen} (same : ∀ t, t ∈ g ↔ t ∈ g') :
    Eval ed g e a ↔ Eval ed g' e a := by
  rw [GraphDen.ext same]

#print axioms Eval.agree
#print axioms Eval.graph_congr
#print axioms Eval.unique
#print axioms Eval.exists_result
#print axioms Eval.fromGraph
#print axioms Eval.terms11
end L4Factoidal.SPARQL.GraphAlgebra
