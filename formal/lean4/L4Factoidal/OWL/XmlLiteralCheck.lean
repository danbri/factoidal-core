/-
OWL 2 Direct Semantics, Tables 7 and 10. OWL 2 Structural Specification
§4.8 refers to RDF Concepts (2004) §5.1 for rdf:XMLLiteral.

This check uses two positive assertions on a functional data property
in one resolved axiom closure. It compares lexical forms supplied to
the Direct Semantics. It neither canonicalizes XML nor decides whether
a source spelling belongs to the lexical space. The proof requires
scoped literals and injectivity on the datatype map's accepted forms.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.DirectXmlLiteral

namespace L4Factoidal.OWL.XmlLiteralCheck
open L4Factoidal.RDF Struct

private def sameSubject : Individual → Individual → Bool
  | .named i, .named j => decide (i = j)
  | .anon i, .anon j => i == j
  | _, _ => false

private theorem sameSubject_iff (i j : Individual) : sameSubject i j = true ↔ i = j := by
  cases i <;> cases j <;> simp [sameSubject]

private def assertion (p : WfIri) : Axiom → Option (Individual × WfLiteral)
  | .dataPropertyAssertion _ q i l =>
    if p = q ∧ (DS.literalTerm l).1 = rdfXMLLiteral then some (i,l) else none
  | _ => none

private def clash (xs : List Axiom) : Axiom → Bool
  | .functionalDataProperty _ p =>
    let es := xs.filterMap (assertion p)
    es.any fun a => es.any fun b =>
      sameSubject a.1 b.1 && decide ((DS.literalTerm a.2).2 ≠ (DS.literalTerm b.2).2)
  | _ => false

/-- False leaves consistency open. -/
def check (xs : List Axiom) : Bool := xs.any (clash xs)

/-- The input can enumerate an axiom set in any order, with repetitions. -/
theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  have each (a : Axiom) : clash xs a = true ↔ clash ys a = true := by
    unfold clash
    split <;> simp only [List.any_eq_true, List.mem_filterMap, same]
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.any_eq_true, same, each]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data}

private theorem assertion_sound {xs : List Axiom} (scope : ∀ a ∈ xs, DS.Scope.axiom v a)
    (sat : I.Satisfies fun a => a ∈ xs) {p : WfIri} {i : Individual} {l : WfLiteral}
    (h : (i,l) ∈ xs.filterMap (assertion p)) :
    (DS.literalTerm l).1 = rdfXMLLiteral ∧ v.literals l ∧
      I.dp p (I.individual i) (I.literal l) := by
  obtain ⟨a,ha,hit⟩ := List.mem_filterMap.mp h
  unfold assertion at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i ok
  cases hit
  obtain ⟨rfl,dt⟩ := ok
  have valid : v.data p ∧ v.individuals i ∧ v.literals l := scope _ ha
  exact ⟨dt,valid.2.2,sat _ ha⟩

theorem sound (v : DS.Vocabulary D) {xs : List Axiom}
    (scope : ∀ a ∈ xs, DS.Scope.axiom v a) (law : DS.XmlLiteral.Injective D)
    (h : check xs = true) : ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rw [DS.satisfiable_iff_satisfied]
  rintro ⟨Obj,Data,I,sat⟩
  obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp h
  unfold clash at hit
  split at hit <;> try contradiction
  simp only [List.any_eq_true, Bool.and_eq_true, sameSubject_iff, decide_eq_true_eq] at hit
  obtain ⟨⟨i,l⟩,hl,⟨j,r⟩,hr,same,ne⟩ := hit
  change i = j at same
  subst j
  obtain ⟨dl,vl,left⟩ := assertion_sound scope sat hl
  obtain ⟨dr,vr,right⟩ := assertion_sound scope sat hr
  exact ne ((DS.XmlLiteral.literal_iff I law vl vr dl dr).mp (sat _ ha _ _ _ left right))

#print axioms check_congr
#print axioms sound

end L4Factoidal.OWL.XmlLiteralCheck
