/-
Controls for numeric consequences of simultaneous data ranges.
-/
import L4Factoidal.OWL.EnumerationOverlapCheck
import L4Factoidal.OWL.NumericWitness

namespace L4Factoidal.OWL.EnumerationOverlapCheckTests
open L4Factoidal.RDF Struct DS.Numeric EnumerationOverlapCheck

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def a := Individual.named ⟨"urn:a",rfl⟩
private def b := Individual.named ⟨"urn:b",rfl⟩
private def int (s : String) : WfLiteral := ⟨⟨s,xsdInteger,none,none⟩,rfl⟩
private def dec (s : String) : WfLiteral := ⟨⟨s,xsdDecimal,none,none⟩,rfl⟩
private def rat (s : String) : WfLiteral := ⟨⟨s,rationalIRI,none,none⟩,rfl⟩

private def fact (c : ClassExpr) := Axiom.classAssertion [] c a
private def need (n : Nat) := fact (.dataMinCard n p none)
private def restrict (ls : List WfLiteral) := Axiom.dataPropertyRange [] p (.oneOf ls)
private def value := Axiom.dataPropertyAssertion [] p a
private def excluded := Axiom.negativeDataPropertyAssertion [] p a
private def decl := Axiom.declaration [] .dataProperty p
private def thing := fact (.cls DS.thing)

-- Two property ranges. The lower bound forces their sole common
-- value to occur. Declarations and owl:Thing are part of the goal.
private def left := restrict [int "1",int "2",int "3",int "4"]
private def right := restrict [int "4",int "5",int "6"]
private def premise := [decl, left, right, thing, need 1]
private def goal := [decl, thing, value (int "4")]

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
  {e : RealValue → V} (laws : Agrees D e)
include laws

theorem consequence : DS.Entails v (fun f => f ∈ premise) (fun f => f ∈ goal) :=
  sound v laws (by decide +kernel)

theorem consistent : DS.Satisfiable v (fun f => f ∈ premise) :=
  NumericWitness.sound v laws (by decide +kernel)

#guard check (premise ++ premise.reverse) (goal.reverse ++ goal)
#guard check premise [excluded (int "5"),value (rat "8/2")]
#guard !check premise [value (int "3")]
#guard !check premise [excluded (dec "4.0")]
#guard !check premise (value (int "6") :: goal)
#guard !check premise [.dataPropertyAssertion [] q a (int "4")]
#guard !check premise [.dataPropertyAssertion [] p b (int "4")]
#guard !check premise [.dataPropertyAssertion [] p (.anon "a") (int "4")]
#guard !check premise [decl,thing]
#guard !check [left,right] goal
#guard !check [left,right,need 0] goal

-- Distinct spellings of the same number represent one data value.
private def aliases :=
  [need 1,restrict [int "+04",rat "12/3",dec "4.000",int "1"],
   restrict [rat "8/2",dec "4.0",int "2"]]
#guard check aliases [value (int "004"),fact (.dataHasValue p (dec "4.0"))]
#guard NumericWitness.check aliases
#guard !check [left,need 1,restrict [int "4",int "3"]] goal
#guard !check [left,need 1,restrict [int "4",dec "3.0"]] goal
#guard !check [left,need 1,restrict [int "4",Literal.string "unsupported"]] goal
#guard !check [need 1,restrict [rat "1/0"]] [value (rat "1/0")]

-- A qualifier and a local restriction at the very same subject
-- can replace the two global range axioms.
#guard check [fact (.dataMinCard 1 p (some (.oneOf [int "4",int "2"]))),
    fact (.dataAllValuesFrom [p] (.oneOf [int "3",int "4"]))] goal
#guard !check [left,need 1,.classAssertion []
    (.dataAllValuesFrom [p] (.oneOf [int "4"])) b] goal

-- Larger bounds can force more than one value. The two occurrences
-- of 3 in the right-hand enumeration cannot witness two successors.
private def pair := [left,restrict [int "3",dec "3.0",int "4",int "5"]]
#guard check (need 2 :: pair) [value (int "3"),value (int "4")]
#guard !check (need 1 :: pair) [value (int "3"),value (int "4")]
#guard check (need 1 :: restrict [int "2",int "4"] :: pair) goal

#print axioms consequence
#print axioms consistent

end L4Factoidal.OWL.EnumerationOverlapCheckTests
