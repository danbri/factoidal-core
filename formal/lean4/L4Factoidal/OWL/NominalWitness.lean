/-
A sufficient model test for OWL 2 Direct Semantics §§2.2–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Each individual denotes the only object. A chosen set of ordinary
classes contains that object. Ordinary properties have no pairs.
This allows nonempty nominals alongside empty classes defined by
positive cardinalities, without assuming the latter have instances.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.NominalWitness
open L4Factoidal.RDF Struct DS

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D) (names : List WfIri)

/-- The supplied names affect ordinary classes only. -/
def containsClass (c : WfIri) : Bool :=
  c == thing || (c != nothing && names.contains c)

def interpretation : Interpretation v Unit (Option V) where
  objNonempty := ⟨()⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c _ := containsClass names c = true
  obj p _ _ := p = topObject
  dp p _ _ := p = topData
  named _ := ()
  anonymous _ := ()
  datatype t y := t = rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = y
  isNamed _ := True
  thing _ := by simp [containsClass]
  nothing _ := by simp [containsClass]; decide
  topObject _ _ := rfl
  bottomObject _ _ := by decide
  topData _ _ := rfl
  bottomData _ _ := by decide
  literalTop _ := .inl rfl
  agrees t ht y := or_iff_right (fun e => D.excludesLiteral (e ▸ ht))
  named_mem _ _ := trivial

private def vacant : ObjPropExpr → Bool
  | .prop p | .inverse p => p != topObject

private theorem no_edge {p : ObjPropExpr} (h : vacant p = true) (x y : Unit) :
    ¬ (interpretation v names).op p x y := by
  cases p <;> simp_all [vacant, Interpretation.op, interpretation]

private theorem no_fillers {p : ObjPropExpr} (h : vacant p = true)
    (x : Unit) (n : Nat) (q : Unit → Prop) :
    ¬ Direct.AtLeast (n + 1) (fun y => (interpretation v names).op p x y ∧ q y) := by
  rintro ⟨f, _, ok⟩
  exact no_edge v names h x _ (ok ⟨0, Nat.zero_lt_succ _⟩).1

private def full : ClassExpr → Bool
  | .cls c => containsClass names c
  | .oneOf xs => !xs.isEmpty
  | .maxCard _ p _ | .allValuesFrom p _ => vacant p
  | _ => false

private def empty : ClassExpr → Bool
  | .cls c => !containsClass names c
  | .someValuesFrom p _ | .hasSelf p | .hasValue p _ => vacant p
  | .minCard (_+1) p _ | .exactCard (_+1) p _ => vacant p
  | _ => false

private theorem full_sound {c : ClassExpr} (h : full names c = true) (x : Unit) :
    (interpretation v names).expr c x := by
  cases c <;> simp only [full] at h <;> try contradiction
  all_goals rw [Interpretation.expr]
  case cls => exact h
  case oneOf xs =>
    cases xs with
    | nil => contradiction
    | cons a as => exact ⟨a, List.mem_cons_self, Subsingleton.elim _ _⟩
  case maxCard => exact no_fillers v names h _ _ _
  case allValuesFrom => exact fun y e => (no_edge v names h _ y e).elim

private theorem empty_sound {c : ClassExpr} (h : empty names c = true) (x : Unit) :
    ¬ (interpretation v names).expr c x := by
  cases c <;> simp only [empty] at h <;> try contradiction
  all_goals rw [Interpretation.expr]
  case cls => exact fun yes => by change containsClass names _ = true at yes; simp [yes] at h
  case someValuesFrom => exact fun ⟨y, e, _⟩ => no_edge v names h _ y e
  case hasValue | hasSelf => exact no_edge v names h _ _
  case minCard n p c =>
    cases n with
    | zero => contradiction
    | succ k => exact no_fillers v names h x k _
  case exactCard n p c =>
    cases n with
    | zero => contradiction
    | succ k => exact fun both => no_fillers v names h x k _ both.1

private def accepts : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. | .sameIndividual .. => true
  | .subClassOf _ a b => empty names a || full names b
  | .equivalentClasses _ cs => cs.all (empty names) || cs.all (full names)
  | .inverseObjectProperties _ p q => vacant p && vacant q
  | .objectPropertyDomain _ p _ | .objectPropertyRange _ p _ => vacant p
  | .objectPropertyCharacteristic _ .functional _ => true
  | .classAssertion _ c _ => full names c
  | _ => false

private theorem accepted (a : Axiom) (h : accepts names a = true) :
    (interpretation v names).holds a := by
  cases a <;> simp only [accepts, Bool.or_eq_true, Bool.and_eq_true,
    Interpretation.holds] at h ⊢ <;> try contradiction
  all_goals try trivial
  case subClassOf =>
    exact fun x hx => h.elim (fun no => (empty_sound v names no x hx).elim)
      (fun yes => full_sound v names yes x)
  case equivalentClasses =>
    intro a ha b hb x
    rcases h with no | yes
    · exact iff_of_false (empty_sound v names (List.all_eq_true.mp no a ha) x)
        (empty_sound v names (List.all_eq_true.mp no b hb) x)
    · exact iff_of_true (full_sound v names (List.all_eq_true.mp yes a ha) x)
        (full_sound v names (List.all_eq_true.mp yes b hb) x)
  case inverseObjectProperties =>
    exact fun x y => iff_of_false (no_edge v names h.1 x y) (no_edge v names h.2 y x)
  case objectPropertyDomain | objectPropertyRange =>
    exact fun x y e => (no_edge v names h x y e).elim
  case objectPropertyCharacteristic anns k p =>
    cases k <;> try contradiction
    exact fun _ _ _ _ _ => Subsingleton.elim _ _
  case classAssertion => exact full_sound v names h _
  case sameIndividual => exact fun _ _ _ _ => trivial

def check (xs : List Axiom) : Bool := xs.all (accepts names)

theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check names xs = check names ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.all_eq_true, same]

theorem sound {xs : List Axiom} (h : check names xs = true) :
    DS.Satisfiable v (fun a => a ∈ xs) :=
  ⟨_, _, interpretation v names, (interpretation v names).satisfies_model
    (fun a ha => accepted v names a (List.all_eq_true.mp h a ha))⟩

#print axioms sound
#print axioms check_congr

end L4Factoidal.OWL.NominalWitness
