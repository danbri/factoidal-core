/-
A finite model witness for OWL 2 Direct Semantics §§2.2–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The input presents the whole, standardised-apart axiom closure. Vocabulary,
structural validity and datatype lexical validity are separate premises.
Failure to find this particular interpretation gives no verdict.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.AssertionWitness
open L4Factoidal.RDF Struct DS

/-! ## Finite sets of objects and cardinalities -/

local instance : DecidableEq Individual := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

/-- Enumerate each object once. Repeated assertions, or two ways of
reaching the same object, cannot supply extra cardinality witnesses. -/
private def distinct {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

private theorem distinct_spec {α : Type} [DecidableEq α] (xs : List α) :
    (distinct xs).Nodup ∧ ∀ x, x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    split
    next hx =>
      refine ⟨ih.1, fun y => ?_⟩
      rw [ih.2, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hx) id⟩
    next hx => simp [ih.1, ih.2, hx]

private def names : Axiom → List Individual
  | .sameIndividual _ is | .differentIndividuals _ is => is
  | .classAssertion _ _ a | .dataPropertyAssertion _ _ a _
  | .negativeDataPropertyAssertion _ _ a _ => [a]
  | .objectPropertyAssertion _ _ a b | .negativeObjectPropertyAssertion _ _ a b => [a,b]
  | _ => []

/-- One object per asserted individual, plus a default object for any
other names. Other models may identify distinct names. -/
private def domain (xs : List Axiom) := Individual.anon "" :: xs.flatMap names
private abbrev Obj (xs : List Axiom) := { i // i ∈ domain xs }
private def den (xs : List Axiom) (a : Individual) : Obj xs :=
  if h : a ∈ domain xs then ⟨a, h⟩ else ⟨.anon "", List.mem_cons_self ..⟩

private def every (xs : List Axiom) (f : Obj xs → Bool) := (domain xs).attach.all f

private theorem every_iff {xs : List Axiom} {f : Obj xs → Bool} :
    every xs f = true ↔ ∀ x, f x = true :=
  ⟨fun h x => List.all_eq_true.mp h x (List.mem_attach ..),
   fun h => List.all_eq_true.mpr fun x _ => h x⟩

/-! ## A candidate interpretation -/

private def states (xs : List Axiom) (c : WfIri) (i : Individual) : Bool :=
  xs.any fun a => match a with
    | .classAssertion _ (.cls d) j => c == d && i == j
    | _ => false

private def excludes (xs : List Axiom) (c : WfIri) (i : Individual) : Bool :=
  xs.any fun a => match a with
    | .classAssertion _ (.complement (.cls d)) j => c == d && i == j
    | _ => false

/-- For a positive assertion about a disjoint union, try each named
alternative not explicitly excluded. The subsequent satisfaction check
enforces both coverage and pairwise disjointness. -/
private def alternative (xs : List Axiom) (c : WfIri) (i : Individual) : Bool :=
  xs.any fun a => match a with
    | .disjointUnion _ u cs => states xs u i && !excludes xs c i &&
        cs.any (fun d => match d with | .cls k => c == k | _ => false)
    | _ => false

private def cls (xs : List Axiom) (c : WfIri) (x : Obj xs) : Bool :=
  c == thing || (c != nothing && (states xs c x.val || alternative xs c x.val))

private def edge (xs : List Axiom) (p : WfIri) (x y : Obj xs) : Bool :=
  p == topObject || (p != bottomObject && xs.any fun a => match a with
    | .objectPropertyAssertion _ (.prop q) i j => p == q && x.val == i && y.val == j
    | .objectPropertyAssertion _ (.inverse q) i j => p == q && x.val == j && y.val == i
    | .objectPropertyCharacteristic _ .reflexive (.prop q)
    | .objectPropertyCharacteristic _ .reflexive (.inverse q) => p == q && x == y
    | _ => false)

private def op (xs : List Axiom) : ObjPropExpr → Obj xs → Obj xs → Bool
  | .prop p => edge xs p
  | .inverse p => fun x y => edge xs p y x

/-- At each subject, the chosen data relation has all values or none.
Literal equality and spelling therefore play no role in this model. -/
private def dp (xs : List Axiom) (p : WfIri) (x : Obj xs) : Bool :=
  p == topData || (p != bottomData && xs.any fun a => match a with
    | .dataPropertyAssertion _ d i _ => p == d && x.val == i
    | _ => false)

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D)

private def interpretation (xs : List Axiom) : Interpretation v (Obj xs) (Option V) where
  objNonempty := ⟨den xs (.anon "")⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c x := cls xs c x = true
  obj p x y := edge xs p x y = true
  dp p x _ := dp xs p x = true
  named i := den xs (.named i)
  anonymous b := den xs (.anon b)
  datatype t w := t = rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = w
  isNamed _ := True
  thing _ := by simp [cls]
  nothing _ := by simp [cls]; decide
  topObject _ _ := by simp [edge]
  bottomObject _ _ := by simp [edge]; decide
  topData _ _ := by simp [dp]
  bottomData _ _ := by simp [dp]; decide
  literalTop _ := .inl rfl
  agrees t ht _ := or_iff_right (fun e => D.excludesLiteral (e ▸ ht))
  named_mem _ _ := trivial

variable {xs : List Axiom}

private theorem individual_eq (i : Individual) : (interpretation v xs).individual i = den xs i := by
  cases i <;> rfl

private theorem op_iff (p : ObjPropExpr) (x y : Obj xs) :
    (interpretation v xs).op p x y ↔ op xs p x y = true := by cases p <;> rfl

/-! ## Class assertions, disjointness and qualified cardinalities -/

private def atom : ClassExpr → Bool
  | .cls _ => true
  | _ => false

private def iri : ClassExpr → WfIri
  | .cls c => c
  | _ => nothing

private theorem atom_eq {c : ClassExpr} (h : atom c = true) : c = .cls (iri c) := by
  cases c <;> first | rfl | contradiction

private def supported : Option ClassExpr → Bool
  | none => true
  | some c => atom c

private def qualifies (xs : List Axiom) (r : ObjPropExpr) (c : Option ClassExpr)
    (x y : Obj xs) : Bool :=
  op xs r x y && match c with
    | none => true
    | some d => cls xs (iri d) y

private def count (xs : List Axiom) (r : ObjPropExpr) (c : Option ClassExpr) (x : Obj xs) : Nat :=
  (distinct ((domain xs).attach.filter (qualifies xs r c x))).length

private theorem count_iff {c : Option ClassExpr} (hc : supported c = true)
    (p : ObjPropExpr) (x : Obj xs) (n : Nat) :
    Direct.AtLeast n (fun y => (interpretation v xs).op p x y ∧
        ∀ d ∈ c, (interpretation v xs).expr d y) ↔ n ≤ count xs p c x := by
  unfold count
  apply Direct.atLeast_iff_length _ (distinct_spec _).1
  intro y
  rw [(distinct_spec _).2, List.mem_filter, and_iff_right (List.mem_attach ..), op_iff]
  cases c with
  | none => simp [qualifies]
  | some d =>
    rw [atom_eq hc]
    simp only [qualifies, Bool.and_eq_true, Option.mem_some_iff, forall_eq',
      Interpretation.expr, iri]
    rfl

private def asserted (xs : List Axiom) (x : Obj xs) : ClassExpr → Bool
  | .cls c => cls xs c x
  | .complement (.cls c) => !cls xs c x
  | .minCard n p c => supported c && decide (n ≤ count xs p c x)
  | .maxCard n p c => supported c && decide (count xs p c x ≤ n)
  | .exactCard n p c => supported c && decide (count xs p c x = n)
  | _ => false

private theorem asserted_ok {x : Obj xs} {c : ClassExpr} (h : asserted xs x c = true) :
    (interpretation v xs).expr c x := by
  cases c
  case complement d =>
    cases d <;> simp only [asserted, Bool.not_eq_true'] at h <;> try contradiction
    rw [Interpretation.expr, Interpretation.expr]
    exact Bool.eq_false_iff.mp h
  all_goals
    simp only [asserted, Bool.and_eq_true, decide_eq_true_eq] at h
    try contradiction
  all_goals rw [Interpretation.expr]
  case cls => exact h
  case minCard => exact (count_iff v h.1 _ _ _).mpr h.2
  case maxCard => rw [count_iff v h.1]; exact Nat.not_lt.mpr h.2
  case exactCard =>
    rw [count_iff v h.1, count_iff v h.1, h.2]
    exact ⟨Nat.le_refl _, Nat.lt_irrefl _⟩

private def apart (xs : List Axiom) (cs : List ClassExpr) : Bool :=
  cs.all atom && cs.all fun a => cs.all fun b =>
    iri a == iri b || every xs fun x => !(cls xs (iri a) x && cls xs (iri b) x)

private theorem apart_ok {cs : List ClassExpr} (h : apart xs cs = true) :
    (interpretation v xs).disjoint cs := by
  obtain ⟨atoms, pairs⟩ := Bool.and_eq_true_iff.mp h
  intro a ha b hb ne x
  have ha' := atom_eq (List.all_eq_true.mp atoms a ha)
  have hb' := atom_eq (List.all_eq_true.mp atoms b hb)
  have chk := List.all_eq_true.mp (List.all_eq_true.mp pairs a ha) b hb
  rcases Bool.or_eq_true_iff.mp chk with eq | far
  · exact False.elim (ne (congrArg Structural.classId
      (ha'.trans ((congrArg ClassExpr.cls (beq_iff_eq.mp eq)).trans hb'.symm))))
  · rw [ha', hb', Interpretation.expr, Interpretation.expr]
    have apartAt := every_iff.mp far x
    simp only [Bool.not_eq_true'] at apartAt
    exact fun both => Bool.eq_false_iff.mp apartAt (Bool.and_eq_true_iff.mpr both)

private def cover (xs : List Axiom) (u : WfIri) (cs : List ClassExpr) : Bool :=
  every xs fun x => cls xs u x == cs.any (fun c => cls xs (iri c) x)

private theorem union_ok {cs : List ClassExpr} {u : WfIri}
    (h : apart xs cs = true) (hu : cover xs u cs = true) (x : Obj xs) :
    (interpretation v xs).cls u x ↔ ∃ a ∈ cs, (interpretation v xs).expr a x := by
  change cls xs u x = true ↔ _
  rw [beq_iff_eq.mp (every_iff.mp hu x), List.any_eq_true]
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  have eq := atom_eq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 c hc)
  rw [eq, Interpretation.expr]
  rfl

/-! ## Relations -/

private def characteristic (xs : List Axiom) (ch : ObjPropChar) (p : ObjPropExpr) : Bool :=
  let r := op xs p
  match ch with
  | .functional => every xs fun x => every xs fun y => every xs fun z =>
      !(r x y && r x z) || y == z
  | .inverseFunctional => every xs fun x => every xs fun y => every xs fun z =>
      !(r x z && r y z) || x == y
  | .reflexive => every xs fun x => r x x
  | .irreflexive => every xs fun x => !r x x
  | .symmetric => every xs fun x => every xs fun y => !r x y || r y x
  | .asymmetric => every xs fun x => every xs fun y => !(r x y && r y x)
  | .transitive => every xs fun x => every xs fun y => every xs fun z =>
      !(r x y && r y z) || r x z

private theorem characteristic_ok {ch : ObjPropChar} {p : ObjPropExpr}
    (h : characteristic xs ch p = true) : (interpretation v xs).characteristic ch p := by
  cases ch <;> simp only [characteristic, every_iff, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, beq_iff_eq] at h <;>
    simp only [Interpretation.characteristic, op_iff]
  · intro x y z a b
    exact (h x y z).resolve_left fun bad => bad (Bool.and_eq_true_iff.mpr ⟨a, b⟩)
  · intro x y z a b
    exact (h x y z).resolve_left fun bad => bad (Bool.and_eq_true_iff.mpr ⟨a, b⟩)
  · exact h
  · exact h
  · exact fun x y a => (h x y).resolve_left fun bad => bad a
  · exact fun x y a b => h x y (Bool.and_eq_true_iff.mpr ⟨a, b⟩)
  · intro x y z a b
    exact (h x y z).resolve_left fun bad => bad (Bool.and_eq_true_iff.mpr ⟨a, b⟩)

/-! ## Validation of the proposed interpretation -/

/-- Stay within the readily checked string fragment. The accepting
theorem itself works uniformly for every supplied datatype map. -/
private def stringTerm (l : WfLiteral) : Bool :=
  l.val.datatype == xsdString ||
  (l.val.datatype == rdfPlainLiteral && l.val.lexicalForm.endsWith "@")

private def accepts (xs : List Axiom) : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .sameIndividual _ is => is.all fun a => is.all fun b => den xs a == den xs b
  | .differentIndividuals _ is => is.all fun a => is.all fun b =>
      a == b || den xs a != den xs b
  | .classAssertion _ c i => asserted xs (den xs i) c
  | .disjointClasses _ cs => apart xs cs
  | .disjointUnion _ c cs => apart xs cs && cover xs c cs
  | .objectPropertyAssertion _ p a b => op xs p (den xs a) (den xs b)
  | .negativeObjectPropertyAssertion _ p a b => !op xs p (den xs a) (den xs b)
  | .objectPropertyCharacteristic _ ch p => characteristic xs ch p
  | .disjointObjectProperties _ ps => ps.all fun p => ps.all fun q =>
      p == q || every xs fun x => every xs fun y => !(op xs p x y && op xs q x y)
  | .dataPropertyAssertion _ p a l => stringTerm l && dp xs p (den xs a)
  | .negativeDataPropertyAssertion _ p a l => stringTerm l && !dp xs p (den xs a)
  | .disjointDataProperties _ ps => ps.all fun p => ps.all fun q =>
      p == q || every xs fun x => !(dp xs p x && dp xs q x)
  | .functionalDataProperty _ p => every xs fun x => !dp xs p x
  | _ => false

private theorem accepted (a : Axiom) (h : accepts xs a = true) :
    (interpretation v xs).holds a := by
  cases a <;> simp only [accepts, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, bne_iff_ne, every_iff] at h <;>
    try contradiction
  all_goals rw [Interpretation.holds]
  case sameIndividual =>
    simp only [individual_eq]
    exact h
  case differentIndividuals =>
    simp only [individual_eq]
    exact fun a ha b hb ne => (h a ha b hb).resolve_left ne
  case classAssertion =>
    rw [individual_eq]
    exact asserted_ok v h
  case disjointClasses => exact apart_ok v h
  case disjointUnion => exact ⟨union_ok v h.1 h.2, apart_ok v h.1⟩
  case objectPropertyAssertion | negativeObjectPropertyAssertion =>
    simp only [individual_eq, op_iff]
    exact h
  case objectPropertyCharacteristic => exact characteristic_ok v h
  case disjointObjectProperties =>
    simp only [op_iff]
    intro p hp q hq ne x y both
    exact (h p hp q hq).resolve_left ne x y (Bool.and_eq_true_iff.mpr both)
  case dataPropertyAssertion | negativeDataPropertyAssertion =>
    rw [individual_eq]
    exact h.2
  case disjointDataProperties =>
    intro p hp q hq ne x _ both
    exact (h p hp q hq).resolve_left ne x (Bool.and_eq_true_iff.mpr both)
  case functionalDataProperty =>
    exact fun x _ _ hx => False.elim (h x hx)
  all_goals trivial

/-- All input axioms must hold in one common candidate model. -/
def check (xs : List Axiom) : Bool := xs.all (accepts xs)

/-- A successful check supplies a Direct Semantics model of the set
of input axioms. The theorem does not require distinct denotations
in every other interpretation of that set. -/
theorem sound {xs : List Axiom} (h : check xs = true) :
    DS.Satisfiable v (fun a => a ∈ xs) :=
  ⟨_, _, interpretation v xs, (interpretation v xs).satisfies_model
    (fun a ha => accepted v a (List.all_eq_true.mp h a ha))⟩

#print axioms sound

section Controls

private def c : WfIri := ⟨"urn:C", rfl⟩
private def d : WfIri := ⟨"urn:D", rfl⟩
private def u : WfIri := ⟨"urn:U", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def i := Individual.named ⟨"urn:i", rfl⟩
private def j := Individual.named ⟨"urn:j", rfl⟩
private def k := Individual.anon "k"
private def text : WfLiteral := ⟨⟨"same", xsdString, none, none⟩, rfl⟩
private def plain : WfLiteral := ⟨⟨"same@", rdfPlainLiteral, none, none⟩, rfl⟩
private def invalid : WfLiteral := ⟨⟨"NaN", xsdInteger, none, none⟩, rfl⟩

#guard check [.disjointClasses [] [.cls c, .cls d, .cls u],
  .classAssertion [] (.cls c) i]
#guard !check [.disjointClasses [] [.cls c, .cls d], .classAssertion [] (.cls c) i,
  .classAssertion [] (.cls d) i]
#guard check [.disjointUnion [] u [.cls d, .cls c],
  .classAssertion [] (.cls u) i, .classAssertion [] (.complement (.cls d)) i]
#guard !check [.disjointUnion [] u [.cls c, .cls d], .classAssertion [] (.cls u) i,
  .classAssertion [] (.complement (.cls d)) i, .classAssertion [] (.complement (.cls c)) i]
#guard check [.disjointObjectProperties [] [.prop p, .prop q],
  .objectPropertyAssertion [] (.prop p) i j, .objectPropertyAssertion [] (.prop q) i k]
#guard !check [.disjointObjectProperties [] [.prop p, .prop q],
  .objectPropertyAssertion [] (.prop p) i j, .objectPropertyAssertion [] (.inverse q) j i]
#guard check [.classAssertion [] (.cls c) j, .differentIndividuals [] [j,k],
  .objectPropertyAssertion [] (.prop p) i j, .objectPropertyAssertion [] (.prop p) i k,
  .classAssertion [] (.maxCard 1 (.prop p) (some (.cls c))) i,
  .classAssertion [] (.exactCard 2 (.prop p) none) i]
#guard !check [.classAssertion [] (.cls c) j, .classAssertion [] (.cls c) k,
  .objectPropertyAssertion [] (.prop p) i j, .objectPropertyAssertion [] (.prop p) i k,
  .classAssertion [] (.maxCard 1 (.prop p) (some (.cls c))) i]
-- Repeated edges and an inverse spelling contribute just one successor.
#guard !check [.objectPropertyAssertion [] (.prop p) i j, .objectPropertyAssertion [] (.prop p) i j,
  .objectPropertyAssertion [] (.inverse p) j i, .classAssertion [] (.minCard 2 (.prop p) none) i]
#guard check [.objectPropertyCharacteristic [] .reflexive (.prop p),
  .objectPropertyCharacteristic [] .irreflexive (.prop q), .functionalDataProperty [] c]
#guard !check [.objectPropertyCharacteristic [] .reflexive (.prop p),
  .objectPropertyCharacteristic [] .irreflexive (.prop p)]
-- Equal data values are compatible with disjoint properties on distinct subjects.
#guard check [.disjointDataProperties [] [p,q,u],
  .dataPropertyAssertion [] p i plain, .dataPropertyAssertion [] q j plain,
  .dataPropertyAssertion [] u k plain]
#guard !check [.disjointDataProperties [] [p,q],
  .dataPropertyAssertion [] p i text, .dataPropertyAssertion [] q i text]
#guard !check [.dataPropertyAssertion [] p i invalid]
#guard !check [.classAssertion [] (.cls nothing) i]
#guard !check [.negativeObjectPropertyAssertion [] (.inverse topObject) i j]
#guard !check [.objectPropertyAssertion [] (.prop bottomObject) i j]

end Controls
end L4Factoidal.OWL.AssertionWitness
