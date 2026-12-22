/-
Sufficient numeric entailment and inconsistency checks for OWL 2 Direct
Semantics, Tables 3, 4, 7 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Only named integer ranges provide finite endpoints in this procedure.
The two endpoints may come from independent constraints. Search compares
endpoints without enumerating values. Failure leaves the question open.
-/
import L4Factoidal.OWL.NumericRangeBounds
import L4Factoidal.OWL.NumericClashes
import L4Factoidal.OWL.IntegerCode

namespace L4Factoidal.OWL.IntegerRangeCheck
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary DS.Numeric

-- Inclusive endpoints. Absence means that this side provides no bound.
private def limits (dt : WfIri) : Option Int × Option Int :=
  if dt.val = xsd "nonNegativeInteger" then (some 0, none)
  else if dt.val = xsd "nonPositiveInteger" then (none, some 0)
  else if dt.val = xsd "positiveInteger" then (some 1, none)
  else if dt.val = xsd "negativeInteger" then (none, some (-1))
  else if dt.val = xsd "long" then (some (-9223372036854775808), some 9223372036854775807)
  else if dt.val = xsd "int" then (some (-2147483648), some 2147483647)
  else if dt.val = xsd "short" then (some (-32768), some 32767)
  else if dt.val = xsd "byte" then (some (-128), some 127)
  else if dt.val = xsd "unsignedLong" then (some 0, some 18446744073709551615)
  else if dt.val = xsd "unsignedInt" then (some 0, some 4294967295)
  else if dt.val = xsd "unsignedShort" then (some 0, some 65535)
  else if dt.val = xsd "unsignedByte" then (some 0, some 255)
  else (none, none)

private theorem limits_sound {dt : WfIri} {z : Int} (hz : inBounds dt z) :
    (∀ lo, (limits dt).1 = some lo → lo ≤ z) ∧ (∀ hi, (limits dt).2 = some hi → z ≤ hi) := by
  rcases inBounds_type hz with h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals simp +decide [limits, inBounds, h] at hz ⊢ <;> omega

private def names (rs : List DataRange) : List WfIri :=
  rs.filterMap fun
    | .datatype t => if integerType t then some t else none
    | _ => none

private def between (rs : List DataRange) (ok : Int → Int → Bool) : Bool :=
  let ts := names rs
  ts.any fun l => ts.any fun u =>
    match (limits l).1, (limits u).2 with
    | some lo, some hi => ok lo hi
    | _, _ => false

private def ranges (xs : List Axiom) (p : WfIri) : List DataRange :=
  xs.filterMap fun
    | .dataPropertyRange _ q r => if p = q then some r else none
    | _ => none

private def demand (p x : WfIri) : Axiom → Option (Nat × Option DataRange)
  | .classAssertion _ (.dataSomeValuesFrom [q] r) (.named y) =>
    if p = q ∧ x = y then some (1,some r) else none
  | .classAssertion _ (.dataMinCard n q r) (.named y)
  | .classAssertion _ (.dataExactCard n q r) (.named y) =>
    if p = q ∧ x = y then some (n,r) else none
  | _ => none

private def forced (xs : List Axiom) (p x : WfIri) (z : Int) : Bool :=
  (xs.filterMap (demand p x)).any fun (n,r) =>
    between (r.toList ++ ranges xs p) fun lo hi =>
      decide (n = (hi - lo + 1).toNat ∧ lo ≤ z ∧ z ≤ hi)

private def goal (xs : List Axiom) : Axiom → Bool
  | .dataPropertyRange _ p (.datatype t) =>
    between (ranges xs p) fun lo hi => decide (inBounds t lo ∧ inBounds t hi)
  | .dataPropertyAssertion _ p (.named x) l => (IntegerCode.read l).any (forced xs p x)
  | .classAssertion _ (.cls t) _ => decide (t = DS.thing)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

/-- Only request numeric map laws if the goal contains a data constraint.
In particular, a lone assertion of Thing needs no such hypothesis. -/
def check (xs ys : List Axiom) : Bool :=
  ys.all (goal xs) && ys.any fun
    | .dataPropertyAssertion .. | .dataPropertyRange .. => true
    | _ => false

private def overflow (n : Nat) (rs : List DataRange) : Bool :=
  between rs fun lo hi => decide ((hi - lo + 1).toNat < n)

def clash (xs : List Axiom) : Bool := NumericClashes.checkWhere overflow xs

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {e : RealValue → V} {P : Data → Prop}
    {rs : List DataRange} {xs : List Axiom} {p x : WfIri}

private theorem names_sound {dt : WfIri} (mem : dt ∈ names rs)
    (valid : ∀ y, P y → ∀ r ∈ rs, I.range r y) :
    integerType dt ∧ ∀ y, P y → I.datatype dt y := by
  obtain ⟨r, hr, eq⟩ := List.mem_filterMap.mp mem
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  cases eq
  refine ⟨by assumption, ?_⟩
  intro y hy
  simpa only [DS.Interpretation.range] using valid y hy _ hr

private theorem between_sound (laws : Agrees D e)
    (valid : ∀ y, P y → ∀ r ∈ rs, I.range r y) {ok : Int → Int → Bool}
    (h : between rs ok = true) : ∃ lo hi, IntegerCover I e P lo hi ∧ ok lo hi = true := by
  obtain ⟨l, hl, rest⟩ := List.any_eq_true.mp h
  obtain ⟨u, hu, hit⟩ := List.any_eq_true.mp rest
  obtain ⟨left, low⟩ := names_sound hl valid
  obtain ⟨right, high⟩ := names_sound hu valid
  split at hit <;> try contradiction
  next lo hi a b =>
    exact ⟨lo, hi, laws.integer_cover I left right
      (fun _ hz => (limits_sound hz).1 _ a) (fun _ hz => (limits_sound hz).2 _ b) low high, hit⟩

private theorem ranges_sound (sat : I.Satisfies fun a => a ∈ xs) {s : Obj}
    (y : Data) (hy : I.dp p s y) : ∀ r ∈ ranges xs p, I.range r y := by
  intro r mem
  obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp mem
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  cases eq
  subst_vars
  exact sat _ ha s y hy

private theorem demand_sound {n : Nat} {r : Option DataRange}
    (sat : I.Satisfies fun a => a ∈ xs) (mem : (n,r) ∈ xs.filterMap (demand p x)) :
    Direct.AtLeast n (I.dataFillers (I.named x) p r) := by
  obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp mem
  have fact := sat _ ha
  unfold demand at eq
  split at eq <;> try contradiction
  all_goals
    split at eq <;> try contradiction
    rename_i same
    obtain ⟨rfl, rfl⟩ := same
    cases eq
    rw [DS.Interpretation.holds, DS.Interpretation.expr] at fact
  · obtain ⟨q, eq, y, edge, inside⟩ := fact
    cases eq
    exact ⟨fun _ => y, fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨edge, fun t ht => by cases ht; exact inside⟩⟩
  · exact fact
  · exact fact.1

private theorem forced_sound (laws : Agrees D e) (sat : I.Satisfies fun a => a ∈ xs)
    {l : WfLiteral} {z : Int} (lit : IntegerCode.read l = some z)
    (h : forced xs p x z = true) : I.dp p (I.named x) (I.literal l) := by
  obtain ⟨⟨n,r⟩,mem,hit⟩ := List.any_eq_true.mp h
  have many := demand_sound sat mem
  have valid : ∀ y, I.dataFillers (I.named x) p r y → ∀ t ∈ r.toList ++ ranges xs p, I.range t y := by
    intro y hy t ht
    rcases List.mem_append.mp ht with localRange | globalRange
    · exact hy.2 t (Option.mem_toList.mp localRange)
    · exact ranges_sound sat y hy.1 t globalRange
  obtain ⟨lo, hi, cover, found⟩ := between_sound laws valid hit
  obtain ⟨size, low, high⟩ := of_decide_eq_true found
  exact (cover.saturated laws many size (IntegerCode.sound lit) low high).1

private theorem goal_sound (laws : Agrees D e) (sat : I.Satisfies fun a => a ∈ xs)
    {a : Axiom} (h : goal xs a = true) : I.holds a := by
  unfold goal at h
  split at h
  · intro s y hy
    obtain ⟨lo, hi, cover, found⟩ := between_sound laws (ranges_sound sat (s := s)) h
    obtain ⟨low, high⟩ := of_decide_eq_true found
    rw [DS.Interpretation.range]
    exact laws.range_of_cover I cover low high y hy
  · simp only [Option.any_eq_true] at h
    obtain ⟨z, lit, hit⟩ := h
    exact forced_sound laws sat lit hit
  · rw [DS.Interpretation.holds, DS.Interpretation.expr, of_decide_eq_true h]
    exact I.thing _
  all_goals first | exact True.intro | contradiction

theorem sound (v : DS.Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro U W J sat
  exact J.satisfies_model fun a mem => goal_sound laws sat
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 a mem)

theorem clash_sound (v : DS.Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {xs : List Axiom} (h : clash xs = true) : ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  refine NumericClashes.soundWhere v (reject := overflow) ?_ h
  intro U W J n rs P many valid hit
  obtain ⟨lo, hi, cover, small⟩ := between_sound laws valid hit
  exact Nat.not_lt_of_le (cover.capacity many) (of_decide_eq_true small)

#print axioms sound
#print axioms clash_sound
end L4Factoidal.OWL.IntegerRangeCheck
