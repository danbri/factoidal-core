/-
Operational use of the integer interval theorems of NumericCardinality.
A full finite interval can witness an exact cardinality. Conversely,
if all its places are required, every value in it is forced. Neither
direction requires enumerating the integers in the interval.

Inputs enumerate structural axiom closures. Success provides evidence
relative to the numerical datatype agreement premise. Failure is
inconclusive. Syntax, vocabulary and DL checks are separate.
-/
import L4Factoidal.OWL.NumericCardinality
import L4Factoidal.OWL.IntegerCode
import L4Factoidal.OWL.DirectExpressionLaws
import L4Factoidal.OWL.SingletonWitness

namespace L4Factoidal.OWL.IntegerIntervalCheck
open L4Factoidal.RDF Struct DS.Numeric

private def width (n : Nat) (l u : WfLiteral) (ok : Int → Int → Bool) : Bool :=
  match IntegerCode.read l, IntegerCode.read u with
  | some lo, some hi => n == (hi - lo + 1).toNat && ok lo hi
  | _, _ => false

/-- Test the set of facets. Duplicate written bounds and their order
do not affect membership. Any extra constraint prevents acceptance. -/
private def accepts (n : Nat) (fs : List (WfIri × WfLiteral)) (ok : Int → Int → Bool) : Bool :=
  fs.any fun a => a.1 == minInclusive && fs.any fun b =>
    b.1 == maxInclusive && fs.all (fun c => c == a || c == b) && width n a.2 b.2 ok

private theorem accepts_sound {n : Nat} {fs : List (WfIri × WfLiteral)} {ok : Int → Int → Bool}
    (h : accepts n fs ok = true) :
    ∃ l u, ∃ lo hi : Int, code l = some ↑lo ∧ code u = some ↑hi ∧
      n = (hi - lo + 1).toNat ∧ ok lo hi = true ∧
      Structural.rangeId (.restriction xsdInteger fs) = Structural.rangeId (interval l u) := by
  simp only [accepts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨f, l⟩, hl, rfl, ⟨g, u⟩, hu, ⟨rfl, all⟩, w⟩ := h
  have same : Structural.members fs = Structural.members [(minInclusive, l), (maxInclusive, u)] := by
    funext c
    apply propext
    simp only [Structural.members, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro mem
      simpa only [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp all c mem
    · rintro (rfl | rfl) <;> assumption
  unfold width at w
  split at w <;> try contradiction
  next lo hi hlo hhi =>
    obtain ⟨size, hit⟩ := (Bool.and_eq_true _ _).mp w
    refine ⟨l, u, lo, hi, IntegerCode.sound hlo, IntegerCode.sound hhi,
      eq_of_beq size, hit, ?_⟩
    rw [Structural.rangeId_eq_iff]
    simp only [interval, Structural.rangeView, Structural.images, same, and_self]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}

private theorem normalized {n : Nat} {p : WfIri} {fs : List (WfIri × WfLiteral)}
    {l u : WfLiteral}
    (eq : Structural.rangeId (.restriction xsdInteger fs) = Structural.rangeId (interval l u)) :
    I.expr (.dataExactCard n p (some (.restriction xsdInteger fs))) =
      I.expr (.dataExactCard n p (some (interval l u))) := by
  apply I.expr_congr
  rw [Structural.classId_eq_iff]
  simp [Structural.classView, eq]

private def fits : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .classAssertion _ (.cls c) _ => c != DS.nothing
  | .classAssertion _ (.dataExactCard n p (some (.restriction t fs))) _
  | .subClassOf _ _ (.dataExactCard n p (some (.restriction t fs))) =>
    t == xsdInteger && p != DS.bottomData && accepts n fs (fun _ _ => true)
  | _ => false

def consistent (xs : List Axiom) : Bool := xs.all fits

private def member (x c : WfIri) : Axiom → Bool
  | .classAssertion _ (.cls k) (.named i) => i == x && k == c
  | _ => false

private def supports (xs : List Axiom) (x p : WfIri) (z : Int) : Axiom → Bool
  | .classAssertion _ (.dataExactCard n q (some (.restriction t fs))) (.named i) =>
    t == xsdInteger && q == p && i == x && accepts n fs (fun l u => decide (l ≤ z ∧ z ≤ u))
  | .subClassOf _ (.cls c) (.dataExactCard n q (some (.restriction t fs))) =>
    t == xsdInteger && q == p && xs.any (member x c) &&
      accepts n fs (fun l u => decide (l ≤ z ∧ z ≤ u))
  | _ => false

private def goal (xs : List Axiom) : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .dataPropertyAssertion _ p (.named x) l =>
    match IntegerCode.read l with
    | some z => xs.any (supports xs x p z)
    | none => false
  | _ => false

def follows (xs ys : List Axiom) : Bool := ys.all (goal xs)

private theorem member_sound (sat : I.Satisfies (fun a => a ∈ xs)) {x c : WfIri}
    (h : xs.any (member x c) = true) : I.expr (.cls c) (I.named x) := by
  obtain ⟨a, ha, ok⟩ := List.any_eq_true.mp h
  unfold member at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨rfl, rfl⟩ := ok
  exact sat _ ha

private theorem fits_exact (v : DS.Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {n : Nat} {p : WfIri} {fs : List (WfIri × WfLiteral)}
    (hp : p ≠ DS.bottomData) (ok : accepts n fs (fun _ _ => true) = true) (x : Unit) :
    (SingletonWitness.witness v).expr
      (.dataExactCard n p (some (.restriction xsdInteger fs))) x := by
  obtain ⟨l, u, lo, hi, hl, hu, size, _, eq⟩ := accepts_sound ok
  rw [normalized eq]
  exact laws.exact_interval _ hl hu size (fun _ => hp)

theorem consistent_sound (v : DS.Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {xs : List Axiom} (h : consistent xs = true) : DS.Satisfiable v (fun a => a ∈ xs) := by
  let J := SingletonWitness.witness v
  refine ⟨Unit, Option V, J, J.satisfies_model ?_⟩
  intro a mem
  have ok := List.all_eq_true.mp h a mem
  unfold fits at ok
  split at ok <;> try contradiction
  all_goals rw [DS.Interpretation.holds]
  all_goals try trivial
  · rw [DS.Interpretation.expr]
    exact bne_iff_ne.mp ok
  all_goals simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  · obtain ⟨⟨rfl, hp⟩, hit⟩ := ok
    exact fits_exact v laws hp hit _
  · obtain ⟨⟨rfl, hp⟩, hit⟩ := ok
    exact fun x _ => fits_exact v laws hp hit x

private theorem forced {e : RealValue → V} (laws : Agrees D e)
    {a : WfLiteral} {z : Int} (ha : IntegerCode.read a = some z)
    {n : Nat} {x : Obj} {p : WfIri} {fs : List (WfIri × WfLiteral)}
    (ok : accepts n fs (fun l u => decide (l ≤ z ∧ z ≤ u)) = true)
    (hx : I.expr (.dataExactCard n p (some (.restriction xsdInteger fs))) x) :
    I.dp p x (I.literal a) := by
  obtain ⟨l, u, lo, hi, hl, hu, size, hit, eq⟩ := accepts_sound ok
  rw [normalized eq] at hx
  obtain ⟨low, high⟩ := of_decide_eq_true hit
  exact laws.saturated_interval I hl hu size hx (IntegerCode.sound ha) low high

private theorem supports_sound {e : RealValue → V} (laws : Agrees D e)
    (sat : I.Satisfies (fun a => a ∈ xs)) {x p : WfIri} {a : WfLiteral} {z : Int}
    (ha : IntegerCode.read a = some z) (h : xs.any (supports xs x p z) = true) :
    I.dp p (I.named x) (I.literal a) := by
  obtain ⟨ax, mem, ok⟩ := List.any_eq_true.mp h
  unfold supports at ok
  split at ok <;> try contradiction
  all_goals simp only [Bool.and_eq_true, beq_iff_eq] at ok
  · obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hit⟩ := ok
    exact forced laws ha hit (sat _ mem)
  · obtain ⟨⟨⟨rfl, rfl⟩, member⟩, hit⟩ := ok
    exact forced laws ha hit (sat _ mem _ (member_sound sat member))

theorem follows_sound (v : DS.Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {xs ys : List Axiom} (h : follows xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro o d J sat
  apply J.satisfies_model
  intro a mem
  have ok := List.all_eq_true.mp h a mem
  unfold goal at ok
  split at ok <;> try contradiction
  all_goals rw [DS.Interpretation.holds]
  all_goals try trivial
  split at ok <;> try contradiction
  next z ha => exact supports_sound laws sat ha ok

#print axioms consistent_sound
#print axioms follows_sound

namespace Tests

private def p : WfIri := ⟨"urn:score", rfl⟩
private def q : WfIri := ⟨"urn:other", rfl⟩
private def x : Individual := .named ⟨"urn:x", rfl⟩
private def y : Individual := .named ⟨"urn:y", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def decl := Axiom.declaration [] .dataProperty p
private def lit (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def dec (s : String) : WfLiteral := ⟨⟨s, xsdDecimal, none, none⟩, rfl⟩
private def exact (n : Nat) (l u : String) :=
  ClassExpr.dataExactCard n p (some (interval (lit l) (lit u)))
private def inclusion := Axiom.subClassOf [] c (exact 3 "1" "3")
private def instanceOf := Axiom.classAssertion [] c x
private def goalAt (s : String) := Axiom.dataPropertyAssertion [] p x (lit s)
private def atX (n : Nat) (l u : String) := Axiom.classAssertion [] (exact n l u) x
private def reversed := Axiom.classAssertion [] (.dataExactCard 4 p
  (some (.restriction xsdInteger [(maxInclusive, lit "1"), (minInclusive, lit "-2"),
    (maxInclusive, lit "1")]))) x

#guard consistent [inclusion, decl, instanceOf]
#guard follows [decl, instanceOf, inclusion] [goalAt "1", decl, goalAt "2", goalAt "3"]
#guard consistent [reversed, atX 0 "4" "2"]
#guard follows [reversed] [goalAt "-2", goalAt "-01", goalAt "0", goalAt "+1"]
#guard follows [atX 1 "3" "3"] [.dataPropertyAssertion [] p x (dec "3.00")]
#guard follows [atX 1000000000001 "-500000000000" "500000000000"] [goalAt "4"]
#guard !consistent [atX 2 "1" "3"]
#guard !consistent [atX 4 "1" "3"]
#guard !consistent [.classAssertion [] (.dataExactCard 3 DS.bottomData
  (some (interval (lit "1") (lit "3")))) x]
#guard !consistent [.classAssertion [] (.dataExactCard 2 p
  (some (interval (dec "1.5") (lit "3")))) x]
#guard !follows [atX 0 "7" "-7"] [goalAt "0"]
#guard !follows [atX 2 "1" "3"] [goalAt "2"]
#guard !follows [instanceOf, inclusion] [goalAt "1", goalAt "4"]
#guard !follows [instanceOf, inclusion] [.dataPropertyAssertion [] q x (lit "2")]
#guard !follows [instanceOf, inclusion] [.dataPropertyAssertion [] p y (lit "2")]
#guard !follows [instanceOf, inclusion] [.dataPropertyAssertion [] p x (dec "2.01")]
#guard !follows [inclusion] [goalAt "1"]
#guard !follows [.classAssertion [] (.dataExactCard 2 p (some (.restriction xsdInteger
  [(minInclusive, lit "1"), (maxInclusive, lit "2"), (maxExclusive, lit "2")]))) x] [goalAt "2"]

end Tests
end L4Factoidal.OWL.IntegerIntervalCheck
