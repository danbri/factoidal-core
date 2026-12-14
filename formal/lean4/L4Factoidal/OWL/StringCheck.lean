/-
A sufficient OWL 2 Direct Semantics check using two distinct string
values as witnesses. The input lists present sets of structural axioms
in one standardised-apart scope. A false result gives no verdict.
Theorems require a map supporting the two specified string datatypes.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.StringCheck
open L4Factoidal.RDF Struct DS.Strings

local instance : DecidableEq Individual := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private structure Fact where
  p : WfIri
  a : Individual
  s : String

private def candidate (l : WfLiteral) : String :=
  if l.val.datatype = xsdString then l.val.lexicalForm
  else (l.val.lexicalForm.dropSuffix "@").toString

/-- The candidate is accepted only on exact reconstruction of the term.
A tagged literal or ill-formed PlainLiteral cannot supply a witness. -/
private def fact : Axiom → Option Fact
  | .dataPropertyAssertion _ p a l =>
    let s := candidate l
    if Text s ∧ (l = plain s ∨ l = Literal.string s) then some ⟨p, a, s⟩ else none
  | _ => none

private def pair (fs : List Fact) (p : WfIri) (a : Individual) : Bool :=
  fs.any fun f => decide (f.p = p ∧ f.a = a) &&
    fs.any fun g => decide (g.p = p ∧ g.a = a ∧ f.s ≠ g.s)

private def inconsistent (fs : List Fact) : Axiom → Bool
  | .functionalDataProperty _ p => fs.any fun f => pair fs p f.a
  | _ => false

def clash (xs : List Axiom) : Bool := xs.any (inconsistent (xs.filterMap fact))

private def supported (fs : List Fact) : Axiom → Bool
  | .declaration .. => true
  | .classAssertion _ (.dataMinCard n p (some (.datatype t))) a =>
    decide (n ≤ 2 ∧ t = xsdString) && pair fs p a
  | _ => false

def follows (xs ys : List Axiom) : Bool := ys.all (supported (xs.filterMap fact))

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
variable (I : DS.Interpretation v Obj Data) (laws : Laws D)

private def trueFact (f : Fact) : Prop :=
  Text f.s ∧ I.dp f.p (I.individual f.a) (I.literal (plain f.s))

include laws in
private theorem facts {xs : List Axiom} (sat : I.Satisfies (fun a => a ∈ xs)) :
    ∀ f ∈ xs.filterMap fact, trueFact I f := by
  intro f hf
  obtain ⟨ax, ha, found⟩ := List.mem_filterMap.mp hf
  unfold fact at found
  split at found
  next _ p a l =>
    dsimp only at found
    split at found
    next h =>
      cases found
      refine ⟨h.1, ?_⟩
      have edge : I.dp p (I.individual a) (I.literal l) := sat _ ha
      rcases h.2 with e | e
      · rwa [e] at edge
      · rwa [e, (laws.literal_string_plain_iff I h.1 h.1).mpr rfl] at edge
    next => contradiction
  next => contradiction

private abbrev filler (p : WfIri) (a : Individual) :=
  I.dataFillers (I.individual a) p (some (.datatype xsdString))

include laws in
private theorem pair_sound {fs : List Fact} (ok : ∀ f ∈ fs, trueFact I f)
    {p : WfIri} {a : Individual} (h : pair fs p a = true) :
    ∃ x y, x ≠ y ∧ filler I p a x ∧ filler I p a y := by
  simp only [pair, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨f, hf, ⟨rfl, rfl⟩, g, hg, hp, ha, ne⟩ := h
  obtain ⟨sf, ef⟩ := ok f hf
  obtain ⟨sg, eg⟩ := ok g hg
  rw [hp, ha] at eg
  refine ⟨_, _, mt (laws.literal_plain_iff I sf sg).mp ne, ⟨ef, ?_⟩, ⟨eg, ?_⟩⟩
  · intro r hr
    cases hr
    rw [DS.Interpretation.range]
    exact laws.plain_mem_string I sf
  · intro r hr
    cases hr
    rw [DS.Interpretation.range]
    exact laws.plain_mem_string I sg

theorem clash_sound (v : DS.Vocabulary D) (laws : Laws D) {xs : List Axiom}
    (h : clash xs = true) : ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨_, _, J, sat⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  obtain ⟨ax, hm, bad⟩ := List.any_eq_true.mp h
  unfold inconsistent at bad
  split at bad
  · obtain ⟨_, _, two⟩ := List.any_eq_true.mp bad
    obtain ⟨x, y, ne, hx, hy⟩ := pair_sound J laws (facts J laws sat) two
    exact ne (sat _ hm _ x y hx.1 hy.1)
  · contradiction

private theorem count {P : Data → Prop} {x y : Data} {n : Nat}
    (ne : x ≠ y) (hx : P x) (hy : P y) (le : n ≤ 2) : Direct.AtLeast n P := by
  refine ⟨fun i => if i.val = 0 then x else y, ?_, ?_⟩
  · intro i j e
    dsimp only at e
    split at e <;> split at e <;> first | contradiction | omega | exact (ne e.symm).elim
  · intro i
    dsimp only
    split <;> assumption

theorem follows_sound (v : DS.Vocabulary D) (laws : Laws D) {xs ys : List Axiom}
    (h : follows xs ys = true) : DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro _ _ J sat
  apply J.satisfies_model
  intro ax ha
  have yes := List.all_eq_true.mp h ax ha
  unfold supported at yes
  split at yes
  · exact True.intro
  · obtain ⟨bound, two⟩ := Bool.and_eq_true _ _ |>.mp yes
    obtain ⟨le, rfl⟩ := of_decide_eq_true bound
    obtain ⟨_, _, ne, hx, hy⟩ := pair_sound J laws (facts J laws sat) two
    rw [DS.Interpretation.holds, DS.Interpretation.expr]
    exact count ne hx hy le
  · contradiction

section Extensionality
variable {xs ys zs ws : List Axiom}

private theorem facts_congr (same : ∀ a, a ∈ xs ↔ a ∈ ys) (f : Fact) :
    f ∈ xs.filterMap fact ↔ f ∈ ys.filterMap fact := by
  simp only [List.mem_filterMap, same]

private theorem pair_congr (same : ∀ a, a ∈ xs ↔ a ∈ ys) (p : WfIri) (a : Individual) :
    pair (xs.filterMap fact) p a = pair (ys.filterMap fact) p a := by
  apply Bool.eq_iff_iff.mpr
  simp only [pair, List.any_eq_true, Bool.and_eq_true, facts_congr same]

/-- The checks factor through set membership, even when the presentation
contains repetitions or changes the order of the evidence. -/
theorem clash_congr (same : ∀ a, a ∈ xs ↔ a ∈ ys) : clash xs = clash ys := by
  have each (a : Axiom) :
      inconsistent (xs.filterMap fact) a = true ↔ inconsistent (ys.filterMap fact) a = true := by
    unfold inconsistent
    split <;> simp only [List.any_eq_true, facts_congr same, pair_congr same]
  apply Bool.eq_iff_iff.mpr
  simp only [clash, List.any_eq_true, same, each]

theorem follows_congr (premises : ∀ a, a ∈ xs ↔ a ∈ ys) (goals : ∀ a, a ∈ zs ↔ a ∈ ws) :
    follows xs zs = follows ys ws := by
  have each (a : Axiom) :
      supported (xs.filterMap fact) a = supported (ys.filterMap fact) a := by
    unfold supported
    split <;> simp only [pair_congr premises]
  apply Bool.eq_iff_iff.mpr
  simp only [follows, List.all_eq_true, goals, each]

end Extensionality

section Controls
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .anon "urn:a"
private def edge (l : WfLiteral) : Axiom := .dataPropertyAssertion [] p a l
private def fn : Axiom := .functionalDataProperty [] p
private def two : Axiom := .classAssertion [] (.dataMinCard 2 p (some (.datatype xsdString))) a
private def x : Axiom := edge (plain "cat")
private def y : Axiom := edge (Literal.string "Cat")
private def same : Axiom := edge (Literal.string "cat")

#guard clash [x, fn, y]
#guard clash [fn, edge (plain "dog"), x]
#guard !clash [fn, x, x, same]
#guard !clash [fn, y, .dataPropertyAssertion [] p b (plain "cat")]
#guard !clash [fn, y, .dataPropertyAssertion [] q a (plain "cat")]
#guard !clash [fn, x, edge (tagged "dog" "en")]
#guard !clash [fn, x, edge (typed "dog")]
#guard !clash [fn, x, edge (plain "\u0000")]
#guard follows [x, y] [two, .declaration [] .dataProperty p]
#guard follows [edge (plain "cat@"), x] [two]
#guard !follows [x, same] [two]
#guard !follows [x, y] [.classAssertion [] (.dataMinCard 3 p (some (.datatype xsdString))) a]
#guard !follows [x, y] [.classAssertion [] (.dataMinCard 2 p (some (.datatype xsdInteger))) a]
#guard !follows [x, y] [two, fn]
end Controls

#print axioms clash_sound
#print axioms follows_sound
#print axioms clash_congr
#print axioms follows_congr

end L4Factoidal.OWL.StringCheck
