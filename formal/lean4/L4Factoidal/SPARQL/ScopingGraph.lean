/-
SPARQL 1.1 Query §§5.1.1 and 18.3.2, and SPARQL 1.2 §18.4
(Working Draft of 22 December 2026). One graph scope is used for the
whole graph algebra expression, including both sides of each join.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql
https://www.w3.org/TR/2026/WD-sparql12-query-20261222/
-/
import L4Factoidal.SPARQL.GraphAlgebra
import L4Factoidal.RDF.GraphRenaming
import L4Factoidal.RDF.FreshScope

namespace L4Factoidal.SPARQL.GraphAlgebra
open L4Factoidal.RDF BagSpec BgpSpec

/-- For fixed active graph evaluation the dataset contributes its
active graph and the names of all its blank nodes. This also permits
a dataset containing other graphs that share some blank nodes. -/
structure Context where
  active : GraphDen
  datasetBlank : BNodeId → Prop
  includesActive : ∀ b, active.Mentions b → datasetBlank b

def Context.single (g : GraphDen) : Context := ⟨g,g.Mentions,fun _ h => h⟩

/-- In the 2013 text graph equivalence means isomorphism, with
disjointness from the dataset and BGP. The draft specifies a uniform
freshening relative to the dataset. Pattern blank labels and terms are
in different roles in the pattern instance mapping. -/
structure Scope (ed : Edition) (ctx : Context) (e : Expression) (g : GraphDen) : Prop where
  same : ctx.active.IsRenaming g
  fresh : ∀ b, g.Mentions b → ¬ ctx.datasetBlank b
  labels : ed = .rec11 → ∀ b, g.Mentions b → ¬ e.UsesBlank b

/-- Conditional on the supplied expression context and source labels.
Choosing one scope binds all solutions of all BGPs in the expression. -/
def Answer (ed : Edition) (ctx : Context) (e : Expression) (g : GraphDen) (a : Bag) : Prop :=
  Admissible ed ctx.active e ∧ Scope ed ctx e g ∧ Eval ed g e a

variable {ed : Edition} {ctx : Context} {g : GraphDen} {e : Expression} {a c : Bag}

private def slotBlanks : Slot → List BNodeId
  | .blank b => [b]
  | _ => []

theorem Expression.Finite.labels (finite : e.Finite) :
    ∃ xs : List BNodeId, ∀ b, e.UsesBlank b → b ∈ xs := by
  induction e with
  | bgp ps =>
    obtain ⟨ps',bound⟩ := finite
    refine ⟨ps'.flatMap fun p => slotBlanks p.s ++ slotBlanks p.o,?_⟩
    rintro b ⟨p,hp,used⟩
    refine List.mem_flatMap.mpr ⟨p,bound p hp,?_⟩
    rcases used with hs | ho
    · simp [hs,slotBlanks]
    · simp [ho,slotBlanks]
  | filter _ _ ih => exact ih finite
  | combine _ _ _ l r =>
    obtain ⟨xs,hx⟩ := l finite.1
    obtain ⟨ys,hy⟩ := r finite.2
    refine ⟨xs ++ ys,fun b used => List.mem_append.mpr ?_⟩
    exact Or.imp (hx b) (hy b) used

/-- A single choice can meet the freshness requirements of both texts,
without placing any extra condition on the blank nodes of the input. -/
theorem Scope.exists_common (finite : e.Finite)
    (bound : ∃ xs : List BNodeId, ∀ b, ctx.datasetBlank b → b ∈ xs) :
    ∃ g, ∀ ed, Scope ed ctx e g := by
  obtain ⟨qs,hq⟩ := finite.labels
  obtain ⟨ds,hd⟩ := bound
  obtain ⟨f,inj,fresh⟩ := exists_fresh_bnodes (fun b => ctx.datasetBlank b ∨ e.UsesBlank b)
    ⟨ds ++ qs,fun b h => List.mem_append.mpr (Or.imp (hd b) (hq b) h)⟩
  refine ⟨ctx.active.rename f,fun _ =>
    ⟨⟨f,fun x _ y _ => inj x y,rfl⟩,?_,?_⟩⟩
  · intro b used known
    obtain ⟨x,_,rfl⟩ := (GraphDen.mentions_rename _ _ _).mp used
    exact fresh x (.inl known)
  · intro _ b used label
    obtain ⟨x,_,rfl⟩ := (GraphDen.mentions_rename _ _ _).mp used
    exact fresh x (.inr label)

theorem Scope.admissible (s : Scope ed ctx e g) (ok : Admissible ed ctx.active e) :
    Admissible ed g e := by
  refine ⟨ok.1,ok.2.1,fun standard => ⟨(ok.2.2.1 standard).1,?_⟩,ok.2.2.2⟩
  obtain ⟨f,_,rfl⟩ := s.same
  rintro _ ⟨t,ht,rfl⟩
  have source := (ok.2.2.1 standard).2 t ht
  change Spec11.Term11 (GraphDen.renameTerm f t.o)
  cases eq : t.o <;> rw [eq] at source <;> exact source

theorem Scope.ground (s : Scope ed ctx e g) (ground : ∀ b, ¬ ctx.active.Mentions b) :
    g = ctx.active := by
  obtain ⟨_,_,rfl⟩ := s.same
  exact GraphDen.rename_fixed fun b h => (ground b h).elim

/-- No restriction on the choice of fresh names beyond Scope. -/
theorem Answer.exists_for_scope (ok : Admissible ed ctx.active e) (s : Scope ed ctx e g)
    (hg : ∃ ts : List Triple, ∀ t ∈ ctx.active, t ∈ ts) : ∃ a, Answer ed ctx e g a := by
  obtain ⟨a,h⟩ := Eval.exists_result ed ok.1 (s.same.finite hg)
  exact ⟨a,ok,s,h⟩

theorem Answer.exists_single (ok : Admissible ed g e)
    (hg : ∃ ts : List Triple, ∀ t ∈ g, t ∈ ts) :
    ∃ scope a, Answer ed (Context.single g) e scope a := by
  obtain ⟨scope,all⟩ := Scope.exists_common (ctx := Context.single g) ok.1
    (GraphDen.mentions_finite hg)
  exact ⟨scope,Answer.exists_for_scope ok (all ed) hg⟩

/-- Equality here is literal equality within the same scope. -/
theorem Answer.unique (x : Answer ed ctx e g a) (y : Answer ed ctx e g c) : a = c :=
  x.2.2.unique y.2.2

/-- Returned blank nodes, including those inside a triple term, are
fresh for the dataset and in the 2013 text also for the query labels. -/
theorem Answer.fresh (h : Answer ed ctx e g a)
    {m : Mapping} (pos : 0 < a.card m) {v : String} {t : Term} (eq : m.value v = some t)
    {b : BNodeId} (occurs : b ∈ termBnodes t) :
    ¬ ctx.datasetBlank b ∧ (ed = .rec11 → ¬ e.UsesBlank b) := by
  obtain ⟨q,hq,place⟩ := h.2.2.fromGraph m pos v t eq
  have used : g.Mentions b := by
    refine ⟨q,hq,List.mem_append.mpr ?_⟩
    rcases place with rfl | rfl | rfl
    · left
      cases s : q.s with
      | iri => simp [s,Subject.toTerm,termBnodes] at occurs
      | bnode => rw [s] at occurs; exact occurs
    · simp [termBnodes] at occurs
    · exact .inr occurs
  exact ⟨h.2.1.fresh b used,fun standard => h.2.1.labels standard b used⟩

theorem Answer.terms11 (h : Answer .rec11 ctx e g a) {m : Mapping} (pos : 0 < a.card m)
    {v : String} {t : Term} (eq : m.value v = some t) : Spec11.Term11 t :=
  h.2.2.terms11 (h.2.1.admissible h.1) pos eq

#print axioms Scope.admissible
#print axioms Scope.ground
#print axioms Answer.terms11
#print axioms Expression.Finite.labels
#print axioms Scope.exists_common
#print axioms Answer.exists_for_scope
#print axioms Answer.exists_single
#print axioms Answer.unique
#print axioms Answer.fresh
end L4Factoidal.SPARQL.GraphAlgebra
