/-
A sufficient test for consequences of qualified Boolean cardinalities.
Inputs enumerate resolved structural axiom closures. Consistency uses a
single model. The consequence test uses evidence for each goal, so
unsupported extra premises never require an assumption of consistency.
A negative result from either test is inconclusive.

The semantic argument assumes a map supporting xsd:boolean. Syntax,
vocabulary membership and DL eligibility are independent premises.
-/
import L4Factoidal.OWL.BooleanSemantics

namespace L4Factoidal.OWL.BooleanCheck
open BooleanSemantics L4Factoidal.RDF Struct

private def fits : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .classAssertion _ (.cls c) _ => c != DS.nothing
  | .classAssertion _ (.dataExactCard 2 p (some (.datatype t))) _
  | .subClassOf _ _ (.dataExactCard 2 p (some (.datatype t))) =>
    t == xsdBoolean && p != DS.bottomData
  | _ => false

/-- Every axiom holds in the common one-object witness. -/
def consistent (xs : List Axiom) : Bool := xs.all fits

private def member (x c : WfIri) : Axiom → Bool
  | .classAssertion _ (.cls k) (.named i) => i == x && k == c
  | _ => false

private def supports (xs : List Axiom) (x p : WfIri) : Axiom → Bool
  | .classAssertion _ (.dataExactCard 2 q (some (.datatype t))) (.named i) =>
    t == xsdBoolean && q == p && i == x
  | .subClassOf _ (.cls c) (.dataExactCard 2 q (some (.datatype t))) =>
    t == xsdBoolean && q == p && xs.any (member x c)
  | _ => false

private def goal (xs : List Axiom) : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .dataPropertyAssertion _ p (.named x) l =>
    (booleanMap.value l).isSome && xs.any (supports xs x p)
  | _ => false

/-- Check each assertion independently. The order and repetition of
written axioms cannot create evidence for a different subject or role. -/
def follows (xs ys : List Axiom) : Bool := ys.all (goal xs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}

theorem consistent_sound (v : DS.Vocabulary D) {e : Bool → V} (laws : Agrees D e)
    {xs : List Axiom} (h : consistent xs = true) : DS.Satisfiable v (fun a => a ∈ xs) := by
  refine ⟨Unit, V, witness v e, (witness v e).satisfies_model ?_⟩
  intro a mem
  have ok := List.all_eq_true.mp h a mem
  unfold fits at ok
  split at ok <;> try contradiction
  all_goals rw [DS.Interpretation.holds]
  all_goals try trivial
  · rw [DS.Interpretation.expr]
    exact bne_iff_ne.mp ok
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
    obtain ⟨rfl, hp⟩ := ok
    exact witness_exact laws v hp _
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
    obtain ⟨rfl, hp⟩ := ok
    exact fun x _ => witness_exact laws v hp x

private theorem member_sound (sat : I.Satisfies (fun a => a ∈ xs)) {x c : WfIri}
    (h : xs.any (member x c) = true) : I.expr (.cls c) (I.named x) := by
  obtain ⟨a, ha, ok⟩ := List.any_eq_true.mp h
  unfold member at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨rfl, rfl⟩ := ok
  exact sat _ ha

private theorem supports_sound (sat : I.Satisfies (fun a => a ∈ xs)) {x p : WfIri}
    (h : xs.any (supports xs x p) = true) :
    I.expr (.dataExactCard 2 p (some (.datatype xsdBoolean))) (I.named x) := by
  obtain ⟨a, ha, ok⟩ := List.any_eq_true.mp h
  unfold supports at ok
  split at ok <;> try contradiction
  all_goals simp only [Bool.and_eq_true, beq_iff_eq] at ok
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ok
    exact sat _ ha
  · obtain ⟨⟨rfl, rfl⟩, hit⟩ := ok
    exact sat _ ha _ (member_sound sat hit)

private theorem valid_literal {e : Bool → V} (laws : Agrees D e)
    {l : WfLiteral} (h : (booleanMap.value l).isSome = true) :
    (DS.literalTerm l).1 = xsdBoolean ∧ v.literals l := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  have dt : (DS.literalTerm l).1 = xsdBoolean :=
    booleanMap.space_name (DS.DatatypeMap.value_mem hb)
  have dir := DS.DatatypeMap.value_direction (D := booleanMap) (l := l)
    (by rw [hb]; simp)
  refine ⟨dt, e b, ?_⟩
  simp only [DS.DatatypeMap.value, dir, if_true, dt, agrees.lexical_eq, Option.map_id, id_eq] at hb
  simp only [DS.DatatypeMap.value, dir, if_true, dt, laws.lexical_eq, hb, Option.map_some]

theorem follows_sound (v : DS.Vocabulary D) {e : Bool → V} (laws : Agrees D e)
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
  obtain ⟨valid, hit⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨dt, hl⟩ := valid_literal (v := v) laws valid
  exact exact_two_literal laws J (supports_sound sat hit) dt hl

#print axioms consistent_sound
#print axioms follows_sound

namespace Tests
private def p : WfIri := ⟨"urn:flag", rfl⟩
private def q : WfIri := ⟨"urn:copy", rfl⟩
private def x : Individual := .named ⟨"urn:x", rfl⟩
private def y : Individual := .named ⟨"urn:y", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def decl := Axiom.declaration [] .dataProperty p
private def pair := ClassExpr.dataExactCard 2 p (some (.datatype xsdBoolean))
private def inclusion := Axiom.subClassOf [] c pair
private def instanceOf := Axiom.classAssertion [] c x
private def fact (r : WfIri) (a : Individual) (s : String) :=
  Axiom.dataPropertyAssertion [] r a ⟨⟨s, xsdBoolean, none, none⟩, rfl⟩

#guard consistent [inclusion, decl, instanceOf]
#guard !consistent [.classAssertion [] (.cls DS.nothing) x]
#guard !consistent [.subClassOf [] c (.dataExactCard 2 DS.bottomData (some (.datatype xsdBoolean)))]
#guard follows [instanceOf, decl, inclusion] [fact p x "true", decl, fact p x "false"]
#guard follows [.classAssertion [] pair x] [fact p x "0", fact p x "1"]
#guard !follows [instanceOf, inclusion] [fact p x "true", fact p y "false"]
#guard !follows [instanceOf, inclusion] [fact q x "true"]
#guard !follows [instanceOf, inclusion] [fact p x "TRUE"]
#guard !follows [instanceOf, inclusion] [fact p (.anon "urn:x") "1"]
#guard !follows [inclusion] [fact p x "false"]
#guard !follows [.classAssertion [] (.dataExactCard 2 p none) x] [fact p x "true"]
#guard !follows [.classAssertion [] (.dataExactCard 2 p (some (.datatype xsdString))) x]
  [fact p x "true"]
#guard !follows [.classAssertion [] (.dataExactCard 1 p (some (.datatype xsdBoolean))) x]
  [fact p x "true"]

end Tests
end L4Factoidal.OWL.BooleanCheck
