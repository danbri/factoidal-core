/-
A sufficient consistency check for local axiom closures under OWL 2
Direct Semantics §§2.2–2.5.

Each ordinary data property has at most one successor at the single
object. A supplied test certifies range membership. No datatype or
datatype-specific algorithm is built into the check. The proof uses
the same interpretation for every axiom. Failure is inconclusive.
The usual vocabulary, lexical and structural premises are separate.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.RangeWitness
open L4Factoidal.RDF Struct

private abbrev Test := WfLiteral → DataRange → Bool
private abbrev Rows := WfIri → Option WfLiteral

/-! ## Choosing candidates -/

private def requested : Axiom → Option ClassExpr
  | .classAssertion _ c _ | .subClassOf _ _ c | .dataPropertyDomain _ _ c => some c
  | .dataPropertyAssertion _ p _ l => some (.dataHasValue p l)
  | .dataPropertyRange _ p r => some (.dataAllValuesFrom [p] r)
  | _ => none

private def literals : DataRange → List WfLiteral
  | .oneOf ls => ls
  | .restriction _ fs => fs.map Prod.snd
  | _ => []

private def propose (p : WfIri) : ClassExpr → List WfLiteral
  | .dataHasValue d l => if p = d then [l] else []
  | .dataSomeValuesFrom [d] r | .dataAllValuesFrom [d] r =>
    if p = d then literals r else []
  | _ => []

/-- A singleton enumeration lets the supplied test recognise other
spellings of an asserted value. Identical terms work unconditionally. -/
private def same (test : Test) (l m : WfLiteral) : Bool :=
  DS.literalTerm l == DS.literalTerm m || test l (.oneOf [m])

private def fits (test : Test) (p : WfIri) (l : WfLiteral) : ClassExpr → Bool
  | .dataHasValue d m => p != d || same test l m
  | .dataSomeValuesFrom [d] r | .dataAllValuesFrom [d] r => p != d || test l r
  | _ => true

private def choose (test : Test) (xs : List Axiom) : Rows :=
  let cs := xs.filterMap requested
  fun p => (cs.flatMap (propose p)).find? fun l => cs.all (fits test p l)

/-! ## Verifying one assignment -/

private def ordinary (p : WfIri) : Bool := p != DS.topData && p != DS.bottomData

private def holdsClass (test : Test) (rows : Rows) : ClassExpr → Bool
  | .cls c => c != DS.nothing
  | .dataHasValue p l => ordinary p && (rows p).any fun m => same test m l
  | .dataSomeValuesFrom ps r =>
    ps.any fun p => ps == [p] && ordinary p && (rows p).any fun m => test m r
  | .dataAllValuesFrom ps r =>
    ps.any fun p => ps == [p] && ordinary p && (rows p).all fun m => test m r
  | _ => false

private def accepts (test : Test) (rows : Rows) : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .classAssertion _ c _ | .subClassOf _ _ c | .dataPropertyDomain _ _ c =>
    holdsClass test rows c
  | .dataPropertyAssertion _ p _ l => holdsClass test rows (.dataHasValue p l)
  | .dataPropertyRange _ p r => holdsClass test rows (.dataAllValuesFrom [p] r)
  | .functionalDataProperty _ p => ordinary p
  | _ => false

def check (test : WfLiteral → DataRange → Bool) (xs : List Axiom) : Bool :=
  xs.all (accepts test (choose test xs))

/-! ## Model and soundness -/

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

/-- The extra data element supplies a nonempty domain even when V is
empty. On every in-scope literal its denotation is the embedded value. -/
private def witness (rows : Rows) : DS.Interpretation v Unit (Option V) where
  objNonempty := ⟨()⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c _ := c ≠ DS.nothing
  obj p _ _ := p = DS.topObject
  dp p _ y := p = DS.topData ∨
    (ordinary p = true ∧ ∃ l, rows p = some l ∧ D.value l = y)
  named _ := ()
  anonymous _ := ()
  datatype t y := t = DS.rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = y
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

variable {rows : Rows} {test : WfLiteral → DataRange → Bool}

private theorem literal_eq (l : WfLiteral) : (witness v rows).literal l = D.value l := by
  unfold DS.Interpretation.literal
  cases D.value l <;> rfl

private theorem edge_iff {p : WfIri} {x : Unit} {y : Option V} (ok : ordinary p = true) :
    (witness v rows).dp p x y ↔
      ∃ l, rows p = some l ∧ (witness v rows).literal l = y := by
  have ne := bne_iff_ne.mp (Bool.and_eq_true_iff.mp ok).1
  simp only [literal_eq]
  simp only [witness, ne, ok, false_or, true_and]

variable (correct : ∀ {Obj Data : Type} (I : DS.Interpretation v Obj Data)
  {l : WfLiteral} {r : DataRange}, test l r = true → I.range r (I.literal l))

section
include correct

private theorem same_sound {l m : WfLiteral} (h : same test l m = true) :
    (witness v rows).literal l = (witness v rows).literal m := by
  rcases Bool.or_eq_true_iff.mp h with equal | hit
  · exact (witness v rows).literal_congr (eq_of_beq equal)
  · have hs := correct (witness v rows) hit
    rw [DS.Interpretation.range] at hs
    obtain ⟨a, ha, eq⟩ := hs
    cases List.mem_singleton.mp ha
    exact eq.symm

private theorem class_sound {c : ClassExpr} {x : Unit} (h : holdsClass test rows c = true) :
    (witness v rows).expr c x := by
  cases c <;> simp only [holdsClass, List.any_eq_true, Option.any_eq_true, Option.all_eq_true,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h <;> try contradiction
  all_goals rw [DS.Interpretation.expr]
  case cls => exact h
  case dataHasValue =>
    obtain ⟨ok, l, hl, same⟩ := h
    exact (edge_iff v ok).mpr ⟨l, hl, same_sound v correct same⟩
  case dataSomeValuesFrom =>
    obtain ⟨p, _, ⟨eq, ok⟩, l, hl, hit⟩ := h
    exact ⟨p, eq, _, (edge_iff v ok).mpr ⟨l, hl, rfl⟩, correct _ hit⟩
  case dataAllValuesFrom =>
    obtain ⟨p, _, ⟨eq, ok⟩, all⟩ := h
    refine ⟨p, eq, ?_⟩
    intro y edge
    obtain ⟨l, hl, rfl⟩ := (edge_iff v ok).mp edge
    exact correct _ (all l hl)

private theorem accepts_sound {a : Axiom} (h : accepts test rows a = true) :
    (witness v rows).holds a := by
  cases a <;> simp only [accepts] at h <;> try contradiction
  all_goals rw [DS.Interpretation.holds]
  case subClassOf => exact fun _ _ => class_sound v correct h
  case classAssertion => exact class_sound v correct h
  case dataPropertyDomain => exact fun _ _ _ => class_sound v correct h
  case dataPropertyAssertion =>
    have edge := class_sound (x := ()) v correct h
    rwa [DS.Interpretation.expr] at edge
  case dataPropertyRange =>
    have every := class_sound (x := ()) v correct h
    rw [DS.Interpretation.expr] at every
    obtain ⟨p, eq, verified⟩ := every
    cases eq
    exact fun _ => verified
  case functionalDataProperty =>
    intro _ y z hy hz
    obtain ⟨l, hl, rfl⟩ := (edge_iff v h).mp hy
    obtain ⟨m, hm, rfl⟩ := (edge_iff v h).mp hz
    cases Option.some.inj (hl.symm.trans hm)
    rfl
  all_goals trivial

theorem sound {xs : List Axiom} (h : check test xs = true) :
    DS.Satisfiable v (fun a => a ∈ xs) :=
  ⟨_, _, witness v (choose test xs), (witness v _).satisfies_model
    (fun a ha => accepts_sound v correct (List.all_eq_true.mp h a ha))⟩

end

#print axioms sound

namespace Tests

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def first := Literal.string "first"
private def shared := Literal.string "shared"
private def last := Literal.string "last"

private def enumerated (l : WfLiteral) : DataRange → Bool
  | .oneOf ls => ls.contains l
  | _ => false

private theorem enumerated_sound {Obj Data : Type} (I : DS.Interpretation v Obj Data)
    {l : WfLiteral} {r : DataRange} (h : enumerated l r = true) : I.range r (I.literal l) := by
  cases r <;> simp only [enumerated, List.contains_iff_mem] at h <;> try contradiction
  rw [DS.Interpretation.range]
  exact ⟨l, h, rfl⟩

private def pair (r t : DataRange) : List Axiom := [
  .subClassOf [] c (.dataSomeValuesFrom [p] r),
  .subClassOf [] c (.dataAllValuesFrom [p] t),
  .classAssertion [] c a]

private def overlapping := pair (.oneOf [first, shared]) (.oneOf [shared, last])

/-- The first proposed literal misses the universal restriction.
Both axioms are satisfied by the next candidate. -/
theorem common_member : DS.Satisfiable v (fun ax => ax ∈ overlapping) :=
  sound v (test := enumerated) (enumerated_sound v) (by decide +kernel)

#guard check enumerated overlapping.reverse
#guard !check enumerated (pair (.oneOf [first]) (.oneOf [last]))
#guard check enumerated (.functionalDataProperty [] p ::
  .dataPropertyAssertion [] p a shared :: .dataPropertyRange [] p (.oneOf [shared]) :: overlapping)
#guard !check enumerated (.classAssertion [] (.dataHasValue p last) a :: overlapping)
#guard check enumerated (.classAssertion [] (.dataHasValue q last) a :: overlapping)
#guard !check enumerated [.dataPropertyAssertion [] DS.bottomData a first]
#guard !check enumerated [.dataPropertyRange [] DS.topData (.oneOf [first])]
#guard !check enumerated [.classAssertion [] (.cls DS.nothing) a]
#guard check enumerated [.dataPropertyRange [] p (.datatype q)]

-- A search control only. Constraining values of universal restrictions
-- are candidates even when the existential supplies no literal.
#guard choose (fun _ _ => true) (pair (.datatype q) (.restriction q [(p, shared)])) p == some shared

#print axioms common_member
end Tests

end L4Factoidal.OWL.RangeWitness
