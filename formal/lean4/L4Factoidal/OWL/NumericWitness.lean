/-
A sufficient consistency test for numeric data restrictions under OWL 2
Direct Semantics §§2.2–2.5. This client constructs a one-object model
with a finite set of rational successors for each ordinary data property.
It neither bounds the data domain nor assumes that the names of different
individuals must coincide in other interpretations.

The input presents the entire standardised-apart axiom closure. Vocabulary,
lexical validity and structural checks are separate. Failure is inconclusive.
-/
import L4Factoidal.OWL.NumericRestrictions
import L4Factoidal.OWL.NumericCode
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.NumericWitness
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary DS DS.Numeric DS.Numeric.RealValue

/-! ## Verifying membership of a proposed successor -/

/-- Try a decimal expansion with a scale proportional to the bit length
of the denominator. Check the proposed equality exactly. -/
private def decimalAt (q : Rat) (k : Nat) : Bool :=
  let m : Rat := ↑(10^k : Nat)
  decide (q = ((q * m).num : Rat) / m)

private def member (t : WfIri) (q : Rat) : Bool :=
  t == realIRI || t == rationalIRI ||
  (t == xsdDecimal && decimalAt q q.den.log2) ||
  decide (inBounds t q.num ∧ q = (q.num : Rat))

private theorem member_ok {t : WfIri} {q : Rat} (h : member t q = true) :
    space t (ofRat q) := by
  simp only [member, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decimalAt, decide_eq_true_eq] at h
  rcases h with ((rfl | rfl) | ⟨rfl, eq⟩) | ⟨b, eq⟩
  · exact space_real _
  · exact (space_rational _).mpr ⟨q, rfl⟩
  · exact (space_decimal _).mpr ⟨q, ⟨_, q.den.log2, eq⟩, rfl⟩
  · exact .inr (.inr (.inr ⟨q.num, b, congrArg ofRat eq⟩))

private def bound (t : WfIri) (q : Rat) (p : WfIri × WfLiteral) : Bool :=
  (readCode p.2).any fun b =>
    (t == rationalIRI || member t b) && decide (Bound p.1.val) &&
    decide ((p.1.val = xsd "minInclusive" ∧ b ≤ q) ∨
            (p.1.val = xsd "maxInclusive" ∧ q ≤ b) ∨
            (p.1.val = xsd "minExclusive" ∧ b < q) ∨
            (p.1.val = xsd "maxExclusive" ∧ q < b))

private def matchesRange (q : Rat) : DataRange → Bool
  | .datatype t => member t q
  | .oneOf ls => ls.any fun l => readCode l == some q
  | .restriction t fs => member t q && fs.all (bound t q)
  | _ => false

variable {V : Type} {D : DatatypeMap V} {e : RealValue → V}
variable (v : Vocabulary D) (laws : Agrees D e)

private abbrev valOf (e : RealValue → V) (q : Rat) := e (ofRat q)

section
include laws
variable {v : Vocabulary D} {Obj Data : Type} (I : Interpretation v Obj Data)

private theorem bound_ok {t : WfIri} {q : Rat} {p : WfIri × WfLiteral}
    (ht : space t (ofRat q)) (h : bound t q p = true) :
    I.facet t p.1 p.2 (I.embed (valOf e q)) := by
  simp only [bound, readCode_eq, Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨b, hb, ⟨base, kind⟩, cmp⟩ := h
  have fs : facetSpace t p.1 (ofRat b) := ⟨space_name ht, kind, base.imp_right member_ok⟩
  refine (laws.facet_iff I fs hb _).mpr ⟨ht, ?_⟩
  simpa only [facet, ofRat_le, ofRat_lt] using cmp

/-- For an enumeration a single matching literal suffices. No assumption
about the other entries is needed to prove positive membership. -/
private theorem range_ok {q : Rat} {r : DataRange} (h : matchesRange q r = true) :
    I.range r (I.embed (valOf e q)) := by
  cases r <;> simp only [matchesRange, readCode_eq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at h <;> try contradiction
  all_goals rw [Interpretation.range]
  case datatype =>
    have m := member_ok h
    exact (laws.datatype_iff I (space_name m) _).mpr m
  case oneOf =>
    obtain ⟨l, hl, eq⟩ := h
    exact ⟨l, hl, laws.literal I eq⟩
  case restriction =>
    have m := member_ok h.1
    exact ⟨(laws.datatype_iff I (space_name m) _).mpr m,
      fun p hp => bound_ok laws I m (h.2 p hp)⟩

end

/-! ## Choosing a candidate interpretation -/

private def asserted : Axiom → Option ClassExpr
  | .classAssertion _ c _ | .subClassOf _ _ c => some c
  | .dataPropertyAssertion _ p _ l => some (.dataHasValue p l)
  | .dataPropertyRange _ p r => some (.dataAllValuesFrom [p] r)
  | _ => none

private def constants : DataRange → List Rat
  | .oneOf ls => ls.filterMap readCode
  | .restriction _ fs => fs.filterMap fun p => readCode p.2
  | _ => []

/-- Initial candidates are explicit values, facet boundaries and a bounded
supply of positive integers for minimum and exact cardinalities.
No cardinality literal can generate more than 256 candidates. -/
private def propose (p : WfIri) : ClassExpr → List Rat
  | .dataHasValue d l => if p = d then (readCode l).toList else []
  | .dataSomeValuesFrom [d] r | .dataAllValuesFrom [d] r =>
    if p = d then constants r else []
  | .dataMinCard n d r | .dataExactCard n d r =>
    if p = d then (r.toList.flatMap constants) ++
      (List.range (min n 256)).map (fun i => ↑(i+1)) else []
  | _ => []

private def keep (p : WfIri) (q : Rat) : ClassExpr → Bool
  | .dataAllValuesFrom [d] r | .dataExactCard _ d (some r) =>
    p != d || matchesRange q r
  | _ => true

private abbrev Rows := WfIri → List Rat

private def candidates (xs : List Axiom) : Rows := fun p =>
  let cs := xs.filterMap asserted
  let values := cs.flatMap (propose p)
  (if values.isEmpty then [0] else values.eraseDups).filter fun q => cs.all (keep p q)

/-- If a property has no positive demand, try giving it no successors.
This works per property so other properties may still have witnesses. -/
private def sparse (xs : List Axiom) : Rows := fun p =>
  let needed := (xs.filterMap asserted).any fun c => match c with
    | .dataHasValue d _ | .dataSomeValuesFrom [d] _ => p == d
    | .dataMinCard n d _ | .dataExactCard n d _ => p == d && n != 0
    | _ => false
  if needed then candidates xs p else []

private def ordinary (p : WfIri) : Bool := p != topData && p != bottomData

private def model (v : Vocabulary D) (e : RealValue → V) (rows : Rows) :
    Interpretation v Unit V where
  objNonempty := ⟨()⟩
  defaultData := valOf e 0
  embed := id
  injective _ _ := id
  cls c _ := c ≠ nothing
  obj p _ _ := p = topObject
  dp p _ y := p = topData ∨ (ordinary p = true ∧ y ∈ (rows p).map (valOf e))
  named _ := ()
  anonymous _ := ()
  datatype t w := t = rdfsLiteral ∨ ∃ a, D.space t a ∧ id a = w
  isNamed _ := True
  thing _ := by decide
  nothing _ := fun h => h rfl
  topObject _ _ := rfl
  bottomObject _ _ := by decide
  topData _ _ := .inl rfl
  bottomData _ _ := by simp [ordinary]; decide
  literalTop _ := .inl rfl
  agrees t ht _ := or_iff_right (fun eq => D.excludesLiteral (eq ▸ ht))
  named_mem _ _ := trivial

variable {rows : Rows} {p : WfIri} {x : Unit} {y : V}

private theorem dp_iff (ok : ordinary p = true) :
    (model v e rows).dp p x y ↔ y ∈ (rows p).map (valOf e) := by
  have ne := bne_iff_ne.mp (Bool.and_eq_true_iff.mp ok).1
  simp [model, ok, ne]

private theorem count {α : Type} {P : α → Prop} {ys : List α}
    (nd : ys.Nodup) (mem : ∀ y, P y ↔ y ∈ ys) (n : Nat) :
    Direct.AtLeast n P ↔ n ≤ ys.length := by
  constructor
  · rintro ⟨f, inj, ok⟩
    have nodup : (List.ofFn f).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj lt e
      simp only [List.getElem_ofFn] at e
      exact Nat.ne_of_lt lt (congrArg Fin.val (inj _ _ e))
    have sub : List.ofFn f ⊆ ys := by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact (mem _).mp (ok i)
    simpa using nodup.length_le_of_subset sub
  · intro le
    refine ⟨fun i => ys[i.val]'(Nat.lt_of_lt_of_le i.isLt le), ?_, ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at nd
      intro i j eq
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
      · exact False.elim (nd _ _ _ _ lt eq)
      · exact eq
      · exact False.elim (nd _ _ _ _ gt eq.symm)
    · exact fun i => (mem _).mpr (List.getElem_mem _)

private def qualifying (rows : Rows) (p : WfIri) (r : Option DataRange) : Bool :=
  ordinary p && decide (rows p).Nodup &&
    (rows p).all fun q => r.toList.all (matchesRange q)

include laws

private theorem count_ok {r : Option DataRange} (h : qualifying rows p r = true)
    (n : Nat) : Direct.AtLeast n ((model v e rows).dataFillers x p r) ↔
      n ≤ (rows p).length := by
  simp only [qualifying, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have nd : ((rows p).map (valOf e)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact h.1.2.imp fun ne eq => ne (ofRat_eq.mp (laws.injective eq))
  rw [← List.length_map (f := valOf e)]
  apply count nd
  intro y
  rw [Interpretation.dataFillers, dp_iff v h.1.1]
  refine and_iff_left_of_imp ?_
  intro hy d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
  exact range_ok laws (model v e rows) (h.2 q hq d (by simpa using hd))

/-! ## Checking all requirements on the same interpretation -/

private def holdsClass (rows : Rows) : ClassExpr → Bool
  | .cls c => c != nothing
  | .dataHasValue p l => ordinary p && (readCode l).any fun q => (rows p).contains q
  | .dataSomeValuesFrom ps r =>
    ps.any fun p => ps == [p] && ordinary p && (rows p).any fun q => matchesRange q r
  | .dataAllValuesFrom ps r =>
    ps.any fun p => ps == [p] && ordinary p && (rows p).all fun q => matchesRange q r
  | .dataMinCard n p r => qualifying rows p r && decide (n ≤ (rows p).length)
  | .dataMaxCard n p r => qualifying rows p r && decide ((rows p).length ≤ n)
  | .dataExactCard n p r => qualifying rows p r && decide (n = (rows p).length)
  | _ => false

private theorem class_ok {c : ClassExpr} (h : holdsClass rows c = true) :
    (model v e rows).expr c x := by
  cases c <;> simp only [holdsClass, readCode_eq, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    List.any_eq_true, List.all_eq_true, Option.any_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at h <;> try contradiction
  all_goals rw [Interpretation.expr]
  case cls => exact h
  case dataHasValue =>
    obtain ⟨ok, q, hq, mem⟩ := h
    rw [laws.literal _ hq, dp_iff v ok]
    exact List.mem_map_of_mem mem
  case dataSomeValuesFrom =>
    obtain ⟨p, _, ⟨eq, ok⟩, q, mem, hr⟩ := h
    exact ⟨p, eq, valOf e q, (dp_iff v ok).mpr (List.mem_map_of_mem mem),
      range_ok laws (model v e rows) hr⟩
  case dataAllValuesFrom =>
    obtain ⟨p, _, ⟨eq, ok⟩, hr⟩ := h
    refine ⟨p, eq, fun y hy => ?_⟩
    obtain ⟨q, mem, rfl⟩ := List.mem_map.mp ((dp_iff v ok).mp hy)
    exact range_ok laws (model v e rows) (hr q mem)
  case dataMinCard => exact (count_ok v laws h.1 _).mpr h.2
  case dataMaxCard => exact fun hn => Nat.not_succ_le_self _ (Nat.le_trans
    ((count_ok v laws h.1 _).mp hn) h.2)
  case dataExactCard =>
    rw [count_ok v laws h.1, count_ok v laws h.1, h.2]
    exact ⟨Nat.le_refl _, Nat.not_succ_le_self _⟩

private def accepted (rows : Rows) : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .classAssertion _ c _ | .subClassOf _ _ c => holdsClass rows c
  | .dataPropertyAssertion _ p _ l => holdsClass rows (.dataHasValue p l)
  | .dataPropertyRange _ p r => holdsClass rows (.dataAllValuesFrom [p] r)
  | .disjointDataProperties _ ds => ds.all fun p => ds.all fun d =>
    p == d || (ordinary p && ordinary d && (rows p).all fun q => !(rows d).contains q)
  | _ => false

private theorem accepted_ok {a : Axiom} (h : accepted rows a = true) :
    (model v e rows).holds a := by
  cases a <;> simp only [accepted, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff] at h <;>
    try contradiction
  all_goals rw [Interpretation.holds]
  case classAssertion => exact class_ok v laws h
  case subClassOf => exact fun _ _ => class_ok v laws h
  case dataPropertyAssertion =>
    have H := class_ok (x := ()) v laws h
    rw [Interpretation.expr] at H
    exact H
  case dataPropertyRange =>
    have H := class_ok (x := ()) v laws h
    rw [Interpretation.expr] at H
    obtain ⟨p, eq, all⟩ := H
    cases eq
    exact fun _ => all
  case disjointDataProperties =>
    intro p hp d hd ne _ y both
    obtain ⟨⟨ok₁, ok₂⟩, disj⟩ := (h p hp d hd).resolve_left ne
    obtain ⟨q, mem, rfl⟩ := List.mem_map.mp ((dp_iff v ok₁).mp both.1)
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp ((dp_iff v ok₂).mp both.2)
    exact disj q mem (List.contains_iff_mem.mpr (ofRat_eq.mp (laws.injective eq) ▸ hb))
  all_goals trivial

/-- A single candidate must satisfy *all* the axioms. Failure of both
candidates does not imply inconsistency. -/
def check (xs : List Axiom) : Bool :=
  xs.all (accepted (candidates xs)) || xs.all (accepted (sparse xs))

private theorem verified {xs : List Axiom} (h : xs.all (accepted rows) = true) :
    DS.Satisfiable v (fun a => a ∈ xs) :=
  ⟨_, _, model v e rows, (model v e rows).satisfies_model
    (fun a ha => accepted_ok v laws (List.all_eq_true.mp h a ha))⟩

omit laws in
theorem sound (v : Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {xs : List Axiom} (h : check xs = true) : DS.Satisfiable v (fun a => a ∈ xs) :=
  (Bool.or_eq_true_iff.mp h).elim (verified v laws) (verified v laws)

#print axioms sound

section Controls

private def prop : WfIri := ⟨"urn:prop", rfl⟩
private def d : WfIri := ⟨"urn:d", rfl⟩
private def a := Individual.named ⟨"urn:a", rfl⟩
private def integerLit (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def decimalLit (s : String) : WfLiteral := ⟨⟨s, xsdDecimal, none, none⟩, rfl⟩
private def rationalLit (s : String) : WfLiteral := ⟨⟨s, rationalIRI, none, none⟩, rfl⟩
private def only (ls : List WfLiteral) :=
  Axiom.classAssertion [] (.dataAllValuesFrom [prop] (.oneOf ls)) a
private def need (n : Nat) := Axiom.classAssertion [] (.dataMinCard n prop none) a
private def tinyInterval : DataRange := .restriction xsdInteger
  [(minInclusive, integerLit "1"), (maxExclusive, integerLit "4")]

#guard check [.classAssertion [] (.dataAllValuesFrom [prop] (.datatype rationalIRI)) a, need 5]
#guard check [only [decimalLit "0.3333333333333333", rationalLit "1/3"], need 2]
#guard !check [only [decimalLit "0.5", rationalLit "1/2"], need 2]
#guard !check [only [integerLit "-0", integerLit "0", rationalLit "0/9"], need 2]
#guard !check [only [rationalLit "1/0"], need 1]
#guard check [only [decimalLit "+0.000"], .dataPropertyAssertion [] prop a (integerLit "-0")]
#guard check [only [integerLit "2", integerLit "3"], only [decimalLit "3.0", integerLit "4"],
  .classAssertion [] (.dataSomeValuesFrom [prop] (.oneOf [integerLit "3"])) a]
#guard check [.classAssertion [] (.dataExactCard 3 prop (some tinyInterval)) a]
#guard !check [.classAssertion [] (.dataExactCard 4 prop (some tinyInterval)) a]
#guard !check [.classAssertion [] (.dataHasValue bottomData (integerLit "1")) a]
#guard !check [.classAssertion [] (.dataAllValuesFrom [topData] (.datatype rationalIRI)) a]
#guard !check [.disjointDataProperties [] [prop, d], .dataPropertyAssertion [] prop a (integerLit "2"),
  .dataPropertyAssertion [] d a (rationalLit "6/3")]
#guard check [.disjointDataProperties [] [prop, d], .dataPropertyAssertion [] prop a (integerLit "2"),
  .dataPropertyAssertion [] d a (rationalLit "7/3")]

private def floatInf : WfLiteral := ⟨⟨"-INF", ⟨xsd "float", rfl⟩, none, none⟩, rfl⟩

#guard check [.classAssertion [] (.dataAllValuesFrom [prop] (.datatype realIRI)) a,
  .classAssertion [] (.dataSomeValuesFrom [prop] (.oneOf [floatInf, integerLit "-0"])) a]
#guard !check [.classAssertion [] (.dataSomeValuesFrom [prop] (.oneOf [floatInf])) a]
#guard !check [need (10^40)]
#guard check [.classAssertion [] (.dataAllValuesFrom [prop] (.datatype xsdDecimal)) a,
  .dataPropertyAssertion [] prop a (rationalLit "1/17179869184")]
#guard !check [.classAssertion [] (.dataAllValuesFrom [prop] (.datatype xsdDecimal)) a,
  .dataPropertyAssertion [] prop a (rationalLit "1/3")]

private def noSuccessor := Axiom.classAssertion [] (.dataMaxCard 0 prop none) a

#guard check [noSuccessor]
#guard check [noSuccessor, only [integerLit "7"], .dataPropertyAssertion [] d a (integerLit "7")]
#guard check [.classAssertion [] (.dataExactCard 0 prop (some tinyInterval)) a]
#guard !check [noSuccessor, need 1]
#guard !check [noSuccessor, .dataPropertyAssertion [] prop a (integerLit "0")]
#guard !check [noSuccessor, .classAssertion [] (.dataSomeValuesFrom [prop] tinyInterval) a]
#guard !check [.classAssertion [] (.dataMaxCard 0 topData none) a]

end Controls
end L4Factoidal.OWL.NumericWitness
