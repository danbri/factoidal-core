/-
Two-object countermodels for OWL 2 Direct Semantics, §§2.2–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A sufficient test on resolved, standardised axiom closures. As in the
Direct Semantics, an OWL reading assumes well-scoped axioms and literals
in the vocabulary. The chosen data properties other than bottom relate
each object to every data value, so no comparison of lexical forms or
datatype-specific evaluation is needed. Failure is inconclusive.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.SeparationWitness
open L4Factoidal.RDF Struct

/-- Separate one name from all others, or realise one class on an
unnamed object while assigning every name to the other object. -/
private inductive Plan where
  | separate (i : WfIri)
  | anonClass (c : WfIri)
  | missingAtWitness (c : WfIri)

private def Plan.named : Plan → WfIri → Bool
  | .separate i, j => j == i
  | .anonClass _, _ | .missingAtWitness _, _ => false

private def Plan.isNamed : Plan → Bool → Prop
  | .separate _, _ => True
  | .anonClass _, x | .missingAtWitness _, x => x = false

private def Plan.cls (m : Plan) (c : WfIri) (x : Bool) : Bool :=
  c == DS.thing || (c != DS.nothing && match m with
    | .separate _ => !x
    | .anonClass target => x || c != target
    | .missingAtWitness target => !x || c != target)

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

private def witness (m : Plan) : DS.Interpretation v Bool (Option V) where
  objNonempty := ⟨false⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c x := m.cls c x = true
  obj p _ _ := p ≠ DS.bottomObject
  dp d _ _ := d ≠ DS.bottomData
  named := m.named
  anonymous _ := false
  datatype t w := t = DS.rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = w
  isNamed := m.isNamed
  thing x := by simp [Plan.cls]
  nothing x := by
    simp [Plan.cls]; decide
  topObject _ _ := by decide
  bottomObject _ _ := fun h => h rfl
  topData _ _ := by decide
  bottomData _ _ := fun h => h rfl
  literalTop _ := .inl rfl
  agrees t ht _ := or_iff_right (fun e => D.excludesLiteral (e ▸ ht))
  named_mem i _ := by cases m <;> simp [Plan.isNamed, Plan.named]

private def total : ObjPropExpr → Bool
  | .prop p | .inverse p => p != DS.bottomObject

private theorem total_sound (m : Plan) {p : ObjPropExpr} (h : total p = true) (x y : Bool) :
    (witness v m).op p x y := by
  cases p <;> exact bne_iff_ne.mp h

/-- The object true can witness an existential even if no individual
name denotes it. Conjunction keeps the same object for every operand. -/
private def member (m : Plan) (x : Bool) : ClassExpr → Bool
  | .cls c => m.cls c x
  | .someValuesFrom p c => total p && member m true c
  | .intersection cs => cs.attach.all fun c => member m x c.val
  | .hasSelf p | .hasValue p _ => total p
  | .dataHasValue d _ => d != DS.bottomData
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem c.property; simp_wf; omega)

private theorem member_sound (m : Plan) {x : Bool} {c : ClassExpr} (h : member m x c = true) :
    (witness v m).expr c x := by
  cases c <;> simp only [member, Bool.and_eq_true] at h <;> try contradiction
  all_goals rw [DS.Interpretation.expr]
  case cls => exact h
  case someValuesFrom => exact ⟨true, total_sound v m h.1 _ _, member_sound m h.2⟩
  case intersection cs =>
    intro d hd
    exact member_sound m (List.all_eq_true.mp h ⟨d, hd⟩ (List.mem_attach cs _))
  case hasSelf | hasValue => exact total_sound v m h _ _
  case dataHasValue => exact bne_iff_ne.mp h
termination_by sizeOf c

/-- In the split model only false belongs to any ordinary atomic
class. In the other model only false belongs to NAMED. -/
private def keyOK : Plan → WfIri → Bool
  | .separate _, c => c != DS.thing
  | .anonClass _, _ | .missingAtWitness _, _ => true

private theorem key_subject (m : Plan) {c : WfIri} (h : keyOK m c = true)
    {x : Bool} (inClass : (witness v m).expr (.cls c) x) (named : m.isNamed x) :
    x = false := by
  cases m with
  | anonClass | missingAtWitness => exact named
  | separate i =>
    have ne : c.val ≠ DS.thing.val := fun e => bne_iff_ne.mp h (Subtype.ext e)
    rw [DS.Interpretation.expr] at inClass
    change (Plan.separate i).cls c x = true at inClass
    simp [Plan.cls, ne] at inClass
    exact inClass.2

private def Plan.individual (m : Plan) : Individual → Bool
  | .named i => m.named i
  | .anon _ => false

private def accepts (m : Plan) : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .hasKey _ (.cls c) _ _ => keyOK m c
  | .classAssertion _ c i => member m (m.individual i) c
  | .subClassOf _ _ c => member m false c && member m true c
  | .objectPropertyAssertion _ p _ _ => total p
  | .dataPropertyAssertion _ d _ _ => d != DS.bottomData
  | _ => false

private theorem accepted (m : Plan) {a : Axiom} (h : accepts m a = true) :
    (witness v m).holds a := by
  unfold accepts at h
  split at h <;> try contradiction
  all_goals rw [DS.Interpretation.holds]
  all_goals try trivial
  · intro x y cx nx cy ny _ _
    exact (key_subject v m h cx nx).trans (key_subject v m h cy ny).symm
  · rename_i c i
    cases i <;> exact member_sound v m h
  · obtain ⟨f, t⟩ := Bool.and_eq_true_iff.mp h
    rintro (_ | _) _
    · exact member_sound v m f
    · exact member_sound v m t
  · exact total_sound v m h _ _
  · exact bne_iff_ne.mp h

private def other (i : WfIri) : Individual → Bool
  | .named j => j != i
  | .anon _ => false

private def splitName (xs : List Axiom) (is : List Individual) : Individual → Bool
  | .named i => is.any (other i) && xs.all (accepts (.separate i))
  | .anon _ => false

/-- Each goal proposes a plan, which must satisfy every premise. -/
private def refutes (xs : List Axiom) : Axiom → Bool
  | .sameIndividual _ is => is.any (splitName xs is)
  | .classAssertion _ (.cls c) (.named _) =>
    !(Plan.anonClass c).cls c false && xs.all (accepts (.anonClass c))
  | .subClassOf _ (.cls sub) (.cls sup) =>
    let m := Plan.missingAtWitness sup
    m.cls sub true && !m.cls sup true && xs.all (accepts m)
  | _ => false

def check (xs ys : List Axiom) : Bool :=
  ys.any (refutes xs)

private theorem counterexample (m : Plan) {xs ys : List Axiom} {a : Axiom}
    (ok : xs.all (accepts m) = true) (goal : a ∈ ys)
    (violated : ∀ σ, ¬ ((witness v m).reassign σ).holds a) :
    ¬ DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  intro entails
  have premise := (witness v m).satisfies_model (O := fun a => a ∈ xs)
    (fun a ha => accepted v m (List.all_eq_true.mp ok a ha))
  obtain ⟨σ, sat⟩ := entails _ _ (witness v m) premise
  exact violated σ (sat a goal)

/-- Failure of one named conclusion is independent of the anonymous
assignment supplied for the conclusion in Direct Semantics §2.4. -/
theorem sound {xs ys : List Axiom} (h : check xs ys = true) :
    ¬ DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  obtain ⟨a, goal, hit⟩ := List.any_eq_true.mp h
  unfold refutes at hit
  split at hit
  · obtain ⟨i, hi, ok⟩ := List.any_eq_true.mp hit
    cases i with
    | anon => contradiction
    | named i =>
      obtain ⟨hs, good⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨j, hj, diff⟩ := List.any_eq_true.mp hs
      cases j with
      | anon => contradiction
      | named j =>
        have ne : j ≠ i := bne_iff_ne.mp diff
        apply counterexample v (.separate i) good goal
        intro σ same
        have eq := same _ hi _ hj
        change (i == i) = (j == i) at eq
        exact ne (eq_of_beq (eq.symm.trans (beq_self_eq_true i)))
  · rename_i c i
    obtain ⟨outside, good⟩ := Bool.and_eq_true_iff.mp hit
    apply counterexample v (.anonClass c) good goal
    intro σ sat
    rw [DS.Interpretation.holds, DS.Interpretation.expr] at sat
    change (Plan.anonClass c).cls c false = true at sat
    simp [sat] at outside
  · rename_i sub sup
    simp only [Bool.and_eq_true] at hit
    apply counterexample v (.missingAtWitness sup) hit.2 goal
    intro σ sat
    have mem := sat true (by rw [DS.Interpretation.expr]; exact hit.1.1)
    rw [DS.Interpretation.expr] at mem
    change (Plan.missingAtWitness sup).cls sup true = true at mem
    simp [mem] at hit
  · contradiction

#print axioms sound

namespace Tests
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def d : ClassExpr := .cls ⟨"urn:D", rfl⟩
private def p : ObjPropExpr := .prop ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def key := Axiom.hasKey [] c [] [q]
private def fact := Axiom.classAssertion []
private def value (x : Individual) := Axiom.dataPropertyAssertion [] q x (Literal.string "v")
private def pair := [key, value b, fact c a, value a]

-- Equal data values imply no identification outside the key class.
#guard check pair [.sameIndividual [] [a, b]]
#guard check pair.reverse [.sameIndividual [] [b, a]]
#guard !check (fact c b :: pair) [.sameIndividual [] [a, b]]
#guard !check pair [.sameIndividual [] [a, a]]
#guard !check pair [.sameIndividual [] [a, .anon "b"]]
#guard !check [.hasKey [] (.cls DS.thing) [] [q], value a, value b] [.sameIndividual [] [a, b]]

-- The existential witness may be outside NAMED, even inside the key class.
private def needs (r : ObjPropExpr) := fact
  (.someValuesFrom r (.intersection [d, .dataHasValue q (Literal.string "v")])) b
private def theory := [key, fact c a, value a, .subClassOf [] d c]
#guard check (needs p :: theory) [fact c a, fact d a]
#guard !check (needs p :: theory) [fact c a]
#guard !check (fact d a :: needs p :: theory) [fact d a]
#guard !check (needs (.inverse DS.bottomObject) :: theory) [fact d a]
#guard !check (needs p :: theory) [fact d (.anon "a")]
#guard !check [] [fact (.cls DS.thing) a]
#guard !check [] []

theorem outside_key_class :
    ¬ DS.Entails v (fun e => e ∈ pair) (fun e => e ∈ [.sameIndividual [] [a, b]]) :=
  sound v (by decide +kernel)

theorem unnamed_filler :
    ¬ DS.Entails v (fun e => e ∈ needs p :: theory) (fun e => e ∈ [fact d a]) :=
  sound v (by decide +kernel)

-- A key need only identify subjects that belong to both NAMED and the
-- key class. The unnamed witness need not belong to the key class.
private def smaller := [key, fact c a, value a, needs p]
private def inclusion := Axiom.subClassOf [] d c
#guard check smaller [inclusion]
#guard !check (inclusion :: smaller) [inclusion]
#guard !check smaller [.subClassOf [] d d]
#guard !check smaller [.subClassOf [] d (.cls DS.thing)]
#guard !check smaller [.subClassOf [] (.cls DS.nothing) c]

theorem missing_inclusion :
    ¬ DS.Entails v (fun e => e ∈ smaller) (fun e => e ∈ [inclusion]) :=
  sound v (by decide +kernel)

#print axioms missing_inclusion
#print axioms outside_key_class
#print axioms unnamed_filler
end Tests

end L4Factoidal.OWL.SeparationWitness
