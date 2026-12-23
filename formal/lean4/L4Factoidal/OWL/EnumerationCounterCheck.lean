/-
OWL 2 Direct Semantics (2012), Tables 4, 5 and 10 and §§2.4–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A sufficient non-entailment check on standardised-apart axiom closures.
Require a model of the premise and a single conclusion axiom that
contradicts it in every model. The conclusion may freely reassign
anonymous individuals. Only assertions about named individuals are
used here. Vocabulary, syntax and datatype validity are separate.
-/
import L4Factoidal.OWL.NumericClashes
import L4Factoidal.OWL.NumericWitness

namespace L4Factoidal.OWL.EnumerationCounterCheck
open L4Factoidal.RDF Struct DS.Numeric

private def target : Axiom → Bool
  | .dataPropertyAssertion _ _ (.named _) l
  | .negativeDataPropertyAssertion _ _ (.named _) l
  | .classAssertion _ (.dataHasValue _ l) (.named _) => (readCode l).isSome
  | _ => false

/-- A clash alone is insufficient because an inconsistent premise
entails every conclusion. A failed search leaves the answer open. -/
def check (xs ys : List Axiom) : Bool :=
  let goals := ys.filter target
  !goals.isEmpty && NumericWitness.check xs &&
    goals.any fun g => NumericClashes.check (g :: xs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V}

/-- Invariance.
Says: The selected axiom keeps its truth when changing the assignment
to anonymous individuals in a fixed interpretation.
Does not say: A matching blank node label denotes the same individual
in the premise and the conclusion. -/
private theorem fixed {v : DS.Vocabulary D} (I : DS.Interpretation v Obj Data)
    (σ τ : String → Obj) {g : Axiom} (ok : target g = true)
    (holds : (I.reassign σ).holds g) : (I.reassign τ).holds g := by
  unfold target at ok
  split at ok
  · exact holds
  · exact holds
  · rw [DS.Interpretation.holds,DS.Interpretation.expr] at holds ⊢
    exact holds
  · contradiction

/-- Soundness.
Says: A successful check witnesses a model of the premise that
cannot model the conclusion under any anonymous assignment.
Does not say: All failures of entailment have this certificate. -/
theorem sound (v : DS.Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {xs ys : List Axiom} (h : check xs ys = true) :
    ¬ DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.mem_filter] at h
  obtain ⟨⟨_,witness⟩,g,⟨mem,ok⟩,clash⟩ := h
  obtain ⟨U,W,I,σ,premise⟩ := NumericWitness.sound v laws witness
  intro ent
  obtain ⟨τ,conclusion⟩ := ent U W I ⟨σ,premise⟩
  refine NumericClashes.sound v laws clash ⟨U,W,I,σ,?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | rest
  · exact fixed I τ σ ok (conclusion _ mem)
  · exact premise a rest

namespace Tests
private def p : WfIri := ⟨"urn:p",rfl⟩
private def a := Individual.named ⟨"urn:a",rfl⟩
private def int (s : String) : WfLiteral := ⟨⟨s,xsdInteger,none,none⟩,rfl⟩
private def value (s : String) := Axiom.dataPropertyAssertion [] p a (int s)
private def rangeOf (s : String) := Axiom.dataPropertyRange [] p (.oneOf [int s,int "4"])
private def xs := [rangeOf "3",rangeOf "5",.classAssertion [] (.dataMinCard 1 p none) a]

#guard check xs [value "5"]
#guard check (xs.reverse ++ xs) [value "4",value "5",value "4"]
#guard check xs [.negativeDataPropertyAssertion [] p a (int "04")]
#guard check xs [.classAssertion [] (.dataHasValue p (int "3")) a]
#guard !check xs [value "+04"]
#guard !check xs [.negativeDataPropertyAssertion [] p a (int "5")]
#guard !check xs [.dataPropertyAssertion [] p (.anon "a") (int "5")]
#guard !check (value "5" :: xs) [value "3"]
#guard !check xs []
end Tests

#print axioms fixed
#print axioms sound
end L4Factoidal.OWL.EnumerationCounterCheck
