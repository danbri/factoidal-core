/-
One family of model witnesses for OWL 2 Direct Semantics.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

An implementation check over presentations of local structural axioms.
All individual names denote the same object. Every ordinary object
property is total and every ordinary class contains that one object.
The test accepts a sufficient collection of shapes. A failed test
makes no statement about consistency.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.SingletonWitness
open L4Factoidal.RDF Struct

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

def witness : DS.Interpretation v Unit (Option V) where
  objNonempty := ⟨()⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c _ := c ≠ DS.nothing
  obj p _ _ := p ≠ DS.bottomObject
  dp p _ _ := p ≠ DS.bottomData
  named _ := ()
  anonymous _ := ()
  datatype t y := t = DS.rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = y
  isNamed _ := True
  thing _ := by decide
  nothing _ := fun h => h rfl
  topObject _ _ := by decide
  bottomObject _ _ := fun h => h rfl
  topData _ _ := by decide
  bottomData _ _ := fun h => h rfl
  literalTop _ := .inl rfl
  agrees t ht _ := by
    have hn : t ≠ DS.rdfsLiteral := fun e => D.excludesLiteral (e ▸ ht)
    simp [hn]
  named_mem _ _ := trivial

private def total : ObjPropExpr → Bool
  | .prop p | .inverse p => p != DS.bottomObject

private theorem total_sound {p : ObjPropExpr} (h : total p = true) (x y : Unit) :
    (witness v).op p x y := by
  cases p <;> simp [total] at h <;> exact h

/-- Keep the syntactic data patterns in this witness to strings
with no language tag. Grammar and vocabulary are premises as above. -/
private def stringTerm (l : WfLiteral) : Bool :=
  l.val.datatype == xsdString ||
  (l.val.datatype == DS.rdfPlainLiteral && l.val.lexicalForm.endsWith "@")

private def full : ClassExpr → Bool
  | .cls c => c != DS.nothing
  | .hasSelf p | .hasValue p _ => total p
  | .someValuesFrom p c => total p && full c
  | .allValuesFrom _ c => full c
  | .intersection cs => cs.attach.all (fun c => full c.val)
  | .oneOf xs => !xs.isEmpty
  | .dataHasValue p l => p != DS.bottomData && stringTerm l
  | _ => false

decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem c.property; simp_wf; omega)

private theorem full_sound {c : ClassExpr} (h : full c = true) (x : Unit) :
    (witness v).expr c x := by
  cases c <;> simp only [full] at h <;> try contradiction
  all_goals rw [DS.Interpretation.expr]
  case cls => exact bne_iff_ne.mp h
  case hasValue => exact total_sound v h _ _
  case hasSelf => exact total_sound v h _ _
  case someValuesFrom =>
    obtain ⟨p, a⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨(), total_sound v p _ _, full_sound a ()⟩
  case allValuesFrom => exact fun y _ => full_sound h y
  case intersection cs =>
    intro d hd
    exact full_sound (List.all_eq_true.mp h ⟨d, hd⟩ (List.mem_attach cs _)) x
  case oneOf xs =>
    cases xs with
    | nil => contradiction
    | cons i is => exact ⟨i, by simp, Subsingleton.elim _ _⟩
  case dataHasValue => exact bne_iff_ne.mp ((Bool.and_eq_true _ _).mp h).1

private def accepts : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange ..
  | .hasKey .. | .sameIndividual .. => true
  | .classAssertion _ c _ | .objectPropertyRange _ _ c | .objectPropertyDomain _ _ c
  | .subClassOf _ _ c => full c
  | .equivalentClasses _ cs => cs.all full
  | .dataPropertyAssertion _ d _ l => d != DS.bottomData && stringTerm l
  | .objectPropertyAssertion _ p _ _ | .subObjectPropertyOf _ _ p => total p
  | .objectPropertyCharacteristic _ k p =>
    match k with
    | .functional | .inverseFunctional | .transitive | .symmetric => true
    | .reflexive => total p
    | _ => false
  | _ => false

private theorem accepts_sound {a : Axiom} (h : accepts a = true) :
    (witness v).holds a := by
  cases a <;> simp only [accepts, DS.Interpretation.holds] at h ⊢ <;>
    try contradiction
  all_goals try trivial
  case subClassOf => exact fun x _ => full_sound v h x
  case equivalentClasses =>
    exact fun c hc d hd x =>
      iff_of_true (full_sound v (List.all_eq_true.mp h c hc) x)
        (full_sound v (List.all_eq_true.mp h d hd) x)
  case subObjectPropertyOf => exact fun x y _ => total_sound v h x y
  case objectPropertyDomain => exact fun x _ _ => full_sound v h x
  case objectPropertyRange => exact fun _ y _ => full_sound v h y
  case objectPropertyCharacteristic _ k p =>
    cases k <;> simp only [DS.Interpretation.characteristic] <;> try contradiction
    · exact fun _ _ _ _ _ => trivial
    · exact fun _ _ _ _ _ => trivial
    · exact fun x => total_sound v h x x
    · exact fun _ _ h => h
    · exact fun _ _ _ h _ => h
  case hasKey => exact fun x y _ _ _ _ _ _ => Subsingleton.elim x y
  case sameIndividual => exact fun _ _ _ _ => trivial
  case dataPropertyAssertion => exact bne_iff_ne.mp ((Bool.and_eq_true _ _).mp h).1
  case classAssertion => exact full_sound v h _
  case objectPropertyAssertion => exact total_sound v h _ _

def check (xs : List Axiom) : Bool := xs.all accepts

theorem sound {xs : List Axiom} (h : check xs = true) :
    DS.Satisfiable v (fun a => a ∈ xs) :=
  ⟨_, _, witness v, (witness v).satisfies_model fun a ha =>
    accepts_sound v (List.all_eq_true.mp h a ha)⟩

theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.all_eq_true, same]

#guard check [.sameIndividual [] [.anon "a", .anon "b"]]
#guard !check [.differentIndividuals [] [.anon "a", .anon "b"]]
#guard !check [.objectPropertyAssertion [] (.inverse DS.bottomObject) (.anon "a") (.anon "b")]
#guard !check [.classAssertion [] (.cls DS.nothing) (.anon "a")]

#print axioms sound
#print axioms check_congr
end L4Factoidal.OWL.SingletonWitness
