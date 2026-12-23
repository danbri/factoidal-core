/-
Reference client for the two readings of Diff in OPTIONAL.
SPARQL Query 1.0 §12.4, 1.1 §18.5 and 1.2 WD (22 December 2026) §18.6.
The text of Diff, the parser grammar and the EBV policy are separate choices.
This module is downstream of both the algebra specification and Query.
-/
import L4Factoidal.SPARQL.Query
import L4Factoidal.SPARQL.LeftJoinRefinement
import L4Factoidal.SPARQL.InlineDataRefinement

namespace L4Factoidal.SPARQL.OptionalQuery
open L4Factoidal.RDF BagSpec BagRefinement

/-- Preserve the reference evaluator's left-to-right traversal when
mixing successful extensions and retained rows. No order is imposed
by the definition of the bag. -/
def ordered (xs ys : SolutionSeq) (test : Binding → Option Bool) : SolutionSeq :=
  xs.flatMap fun x => leftJoinRec11 [x] ys test

theorem ordered_bag (xs ys : SolutionSeq) (test : Binding → Option Bool) :
    bag (ordered xs ys test) = bag (leftJoinRec11 xs ys test) := by
  apply Bag.ext
  intro m
  induction xs with
  | nil => simp [ordered,leftJoinRec11,union,join,bag]
  | cons x xs ih =>
    simp only [ordered,leftJoinRec11,union,join,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.filter_append,List.filter_cons,List.filter_nil,
      bag,List.map_append,List.count_append] at ih ⊢
    split <;> simp only [List.map_cons,
      List.map_nil,List.count_nil,List.count_cons] <;> omega

/-- The right operand runs in the same effective dataset and active
graph as the left. A modified pattern also carries the failure of
the right operand, even when it produces no solutions. The supplied
condition must make no SERVICE calls of its own. -/
def conditional (ed : DiffText) (ds : Dataset) (l r : GraphPattern)
    (test : Graph → Binding → Option Bool) : GraphPattern :=
  match ed with
  | .wd12 => .leftJoin l r (fun active t => (test active t).getD false) none
  | .rec10 | .rec11 =>
      .modified (fun active xs => ordered xs (r.evalIn ds active) (test active)) l
        (some (fun active _ => r.serviceFailure ds active))

theorem conditional_service (ed : DiffText) (ds : Dataset) (l r : GraphPattern)
    (test : Graph → Binding → Option Bool) (active : Graph) :
    (conditional ed ds l r test).serviceFailure ds active =
      (l.serviceFailure ds active).or (r.serviceFailure ds active) := by
  cases ed <;> simp only [conditional,GraphPattern.serviceFailure]
  cases r.serviceFailure ds active <;> rfl

/-- At an actual OPTIONAL node only joined rows need an extensional
interpretation for the test. Duplicate solutions are unrestricted. -/
theorem conditional_spec (ed : DiffText) (ds : Dataset) (l r : GraphPattern)
    (test : Graph → Binding → Option Bool) (active : Graph) {f : Condition}
    (hx : RowsOK (l.evalIn ds active))
    (ok : ∀ t ∈ join (l.evalIn ds active) (r.evalIn ds active), test active t = f (mapping t)) :
    LeftJoin ed f (bag (l.evalIn ds active)) (bag (r.evalIn ds active))
      (bag ((conditional ed ds l r test).evalIn ds active)) := by
  cases ed with
  | rec10 | rec11 =>
    rw [conditional,GraphPattern.evalIn,ordered_bag]
    exact leftJoinRec11_spec hx _ ok
  | wd12 =>
    rw [conditional,GraphPattern.evalIn,hashLeftJoin_eq_leftJoin]
    apply leftJoin_spec_on_join hx
    intro t ht
    rw [ok t ht]
    cases f (mapping t) <;> simp

#print axioms ordered_bag
#print axioms conditional_service
#print axioms conditional_spec

mutual

/-- Compile to a function of the outer mapping so LATERAL can specialize
its right operand. Inspect both children during compilation, including
ones that will have no input rows. Decline any expression that could
silently re-enter the ordinary evaluator for a nested OPTIONAL. -/
def compile (ed : DiffText) (ds : Dataset) (env : EvalEnv) (p : QueryPattern) :
    Option (Binding → GraphPattern) := do
  match p with
  | .empty | .bgp _ | .values _ _ | .propertyPath _ _ _ =>
      return fun mu => p.lowerWith env mu
  | .join l r =>
      let left ← compile ed ds env l
      let right ← compile ed ds env r
      return fun mu => .join (left mu) (right mu)
  | .leftJoin l r c =>
      let evaluate ← expression ed ds env c
      let left ← compile ed ds env l
      let right ← compile ed ds env r
      return fun mu => conditional ed ds (left mu) (right mu) fun active row =>
        let binding := mu.merge row
        ebvFor env.ebvVersion (Expr.evalIn env binding (evaluate active binding))
  | .filter c q =>
      let evaluate ← expression ed ds env c
      let inner ← compile ed ds env q
      return fun mu => .filter (fun active row =>
        let binding := mu.merge row
        ebvOrFalse (Expr.evalIn env binding (evaluate active binding))) (inner mu) none
  | .bind e v q =>
      let evaluate ← expression ed ds env e
      let inner ← compile ed ds env q
      return fun mu => .bind (fun active row =>
        let binding := mu.merge row
        (Expr.evalIn env binding (evaluate active binding)).toTerm?) v (inner mu) none
  | .union l r =>
      let left ← compile ed ds env l
      let right ← compile ed ds env r
      return fun mu => .union (left mu) (right mu)
  | .minus l r =>
      let left ← compile ed ds env l
      let right ← compile ed ds env r
      return fun mu => .minus (left mu) (right mu)
  | .graph name q =>
      let inner ← compile ed ds env q
      return fun mu => .graph (substPatternTerm mu name) (inner mu)
  | .lateral l r =>
      let left ← compile ed ds env l
      let right ← compile ed ds env r
      return fun mu => .lateral (left mu) fun row => right (mu.merge row)
  | .service i silent q =>
      let inner ← compile ed ds env q
      return fun mu => .service i.val (env.resolveService i.val) silent (inner mu)
  | .serviceVar v silent q =>
      let inner ← compile ed ds env q
      return fun mu => match mu.lookup v with
        | some (.iri i) => .service i.val (env.resolveService i.val) silent (inner mu)
        | _ => .serviceVar v env.resolveService silent (inner mu)
  | .subSelect q =>
      guard q.expressionsOutsidePatternExistsFree
      match q with
      | .mk form _ body _ _ _ _ _ =>
          let inner ← compile ed ds env body
          return fun mu => .modified (fun active => selectPost env active q)
            (inner (lateralVisibleMu mu form body)) none

/-- EXISTS in FILTER, BIND and OPTIONAL conditions uses the same edition,
active graph and outer binding, including through Boolean connectives.
Keep the logical operators in the expression evaluator to preserve its
error truth tables. Reject subexpressions outside this fragment and
possible SERVICE calls inside EXISTS, which need a failure channel. -/
def expression (ed : DiffText) (ds : Dataset) (env : EvalEnv) (e : Expr) :
    Option (Graph → Binding → Expr) := do
  if e.existsFree then return fun _ _ => e
  match e with
  | .existsPat p =>
      guard (!p.mentionsService)
      let inner ← compile ed ds env p
      return fun active mu => .boolLit (!(inner mu |>.evalIn ds active).isEmpty)
  | .notExistsPat p =>
      guard (!p.mentionsService)
      let inner ← compile ed ds env p
      return fun active mu => .boolLit (inner mu |>.evalIn ds active).isEmpty
  | .not arg =>
      let sub ← expression ed ds env arg
      return fun active mu => .not (sub active mu)
  | .and a b =>
      let lhs ← expression ed ds env a
      let rhs ← expression ed ds env b
      return fun active mu => .and (lhs active mu) (rhs active mu)
  | .or a b =>
      let lhs ← expression ed ds env a
      let rhs ← expression ed ds env b
      return fun active mu => .or (lhs active mu) (rhs active mu)
  | _ => none
end

inductive Failure where
  | expectedSelect
  | unsupportedExists
  | service (error : ServiceFailure)

/-- Opt-in reference SELECT. The caller still chooses the grammar
at parse time and sets the EBV policy in the environment. No changes
to the default engine or its backend agreement claims. -/
def select (ed : DiffText) (env : EvalEnv) (ds : Dataset) (q : Query) :
    Except Failure (List VarName × SolutionSeq) := do
  let .select _ := q.form | throw .expectedSelect
  if !q.expressionsOutsidePatternExistsFree then throw .unsupportedExists
  let (ds', active) := applyDataset q.dataset ds ds.default
  let env := { env with dataset := some ds' }
  let some lower := compile ed ds' env q.pattern.rewriteBnodes | throw .unsupportedExists
  let pattern := lower Binding.empty
  if q.mentionsService then
    if let some f := pattern.serviceFailure ds' active then throw (.service f)
  return (q.projectedVars, selectPost env active q (pattern.evalIn ds' active))

/-- A fragment with a complete account of both operands. The supplied
bags may be any denotations of the two data blocks. The hypothesis on
the condition is confined to the merges that can actually occur. -/
theorem compile_values (ed : DiffText) (ds : Dataset) (env : EvalEnv) (active : Graph)
    (mu : Binding) {vl vr rows₁ rows₂ a b} (ha : InlineData vl rows₁ a)
    (hb : InlineData vr rows₂ b) {c : Expr} (free : c.existsFree = true)
    {f : Condition}
    (ok : ∀ t ∈ join (evalValues vl rows₁) (evalValues vr rows₂),
      ebvFor env.ebvVersion (Expr.evalIn env (mu.merge t) c) = f (mapping t)) :
    ∃ plan, compile ed ds env (.leftJoin (.values vl rows₁) (.values vr rows₂) c) = some plan ∧
      LeftJoin ed f a b (bag ((plan mu).evalIn ds active)) := by
  let test := fun (_ : Graph) (t : Binding) =>
    ebvFor env.ebvVersion (Expr.evalIn env (mu.merge t) c)
  refine ⟨fun outer => conditional ed ds (.values vl rows₁) (.values vr rows₂)
    (fun _ t => ebvFor env.ebvVersion (Expr.evalIn env (outer.merge t) c)), ?_, ?_⟩
  · simp only [compile,QueryPattern.lowerWith]
    rw [expression.eq_def, free]
    simp only [if_true]
    rfl
  · rw [ha.unique (values_spec _ _ ha.1 ha.2.1), hb.unique (values_spec _ _ hb.1 hb.2.1)]
    have h := conditional_spec ed ds (.values vl rows₁) (.values vr rows₂) test active (f := f)
    simp only [GraphPattern.evalIn] at h
    exact h (values_ok _ _ ha.1 ha.2.1) ok

#print axioms compile_values

end L4Factoidal.SPARQL.OptionalQuery
