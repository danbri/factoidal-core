/-
Checks for the finite xsd:pattern client of OWL 2 Direct Semantics.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Strings
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#regexs

False means this client has not proved a contradiction. Tests of
unsupported syntax make no claim of validity or satisfiability.
-/
import L4Factoidal.OWL.PatternCheck

namespace L4Factoidal.OWL.PatternCheck.Tests
open L4Factoidal.RDF Struct DS

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def r : WfIri := ⟨"urn:r", rfl⟩
private def i := Individual.named ⟨"urn:i", rfl⟩
private def j := Individual.named ⟨"urn:j", rfl⟩
private def a := ClassExpr.cls ⟨"urn:A", rfl⟩
private def text := Literal.string
private def restriction (l : WfLiteral) := DataRange.restriction xsdString [(Pattern.iri,l)]
private def pattern (s : String) := restriction (text s)
private def someIn (d : DataRange) := Axiom.classAssertion [] (.dataSomeValuesFrom [p] d) i
private def allIn (d : DataRange) := Axiom.classAssertion [] (.dataAllValuesFrom [p] d) i
private def minimum (n : Nat) (d : DataRange) :=
  Axiom.classAssertion [] (.dataMinCard n p (some d)) i
private def excludes := Axiom.negativeDataPropertyAssertion [] p i
private def deny (s : String) := excludes (text s)
private def abac := pattern "a(b|c)"

/-! ## Distinct values and lower cardinalities -/

#guard check [minimum 3 abac]
#guard !check [minimum 2 abac]
#guard check [minimum 2 abac, deny "ab"]
#guard !check [minimum 1 abac, deny "ac", deny "ac"]
#guard check [minimum 1 abac, deny "ac", deny "ab"]
#guard !check [minimum 0 abac, deny "ac", deny "ab"]
#guard check [minimum 3 (pattern "x|x|y")]
#guard !check [minimum 2 (pattern "x|x|y")]
#guard check [minimum 2 (pattern "a(b|b)c")]
#guard check [.classAssertion [] (.dataExactCard 3 p (some abac)) i]
#guard !check [someIn abac, deny "ab", deny "xac"]
#guard !check [someIn abac, deny "ab", deny "AC"]

-- An empty branch denotes the empty string. Distinct presentations
-- of it still contribute just one possible filler.
#guard !check [someIn (pattern "")]
#guard check [someIn (pattern ""), deny ""]
#guard check [minimum 2 (pattern "|")]
#guard !check [minimum 2 (pattern "|x|")]
#guard check [someIn (pattern "a(|b)"), deny "a", deny "ab"]
#guard !check [someIn (pattern "a(|b)"), deny "", deny "ab"]

/-! ## Exclusions and selected string spellings -/

#guard check [someIn abac, allIn (.complement (.oneOf [text "ab", text "ac"]))]
#guard check [someIn abac, excludes (Strings.plain "ab"), deny "ac"]
#guard check [someIn (restriction (Strings.plain "a(b|c)")), deny "ab", deny "ac"]
#guard check [someIn (restriction (Strings.plain "@")), excludes (Strings.plain "@")]
#guard !check [someIn abac, excludes (Strings.tagged "ab" "en"), deny "ac"]
#guard !check [someIn abac, excludes (Strings.typed "ac"), deny "ab"]
#guard !check [someIn abac, deny "ab", .negativeDataPropertyAssertion [] p j (text "ac")]
#guard !check [someIn abac, deny "ab", .negativeDataPropertyAssertion [] q i (text "ac")]

-- Restrictions on all values do not force even one filler. A lower
-- cardinality, a value assertion or an existential changes that.
private def forbid := allIn (.complement (.oneOf [text "ab", text "ac"]))
#guard !check [allIn abac, forbid]
#guard check [allIn abac, forbid, .classAssertion [] (.dataMinCard 1 p none) i]
#guard !check [allIn abac, forbid, .classAssertion [] (.dataMinCard 0 p none) i]
#guard check [allIn abac, forbid, .dataPropertyAssertion [] p i (text "ab")]
#guard !check [allIn abac, forbid, .dataPropertyAssertion [] p j (text "ab")]
#guard check [.dataPropertyRange [] p abac, forbid, .classAssertion [] (.dataMinCard 1 p none) i]
#guard !check [.dataPropertyRange [] q abac, forbid, .classAssertion [] (.dataMinCard 1 p none) i]

/-! ## Unsupported or ill-formed input cannot establish a finite bound -/

private def unsupported (s : String) : Bool := !check [minimum 100 (pattern s)]
#guard ["a.*", "a+", "a?", "a{2}", "a\\.", "[ab]", "(a)(b)", "a(b", "a)b", "((a))"].all
  unsupported
#guard unsupported (String.ofList [Char.ofNat 0])
#guard !check [minimum 3 (restriction (Strings.tagged "a(b|c)" "en"))]
#guard !check [minimum 3 (restriction (Strings.typed "a(b|c)"))]
#guard !check [minimum 3 (.restriction xsdInteger [(Pattern.iri, text "1|2")])]
#guard !check [minimum 3 (.restriction xsdString [(q, text "a(b|c)")])]

/-! ## OWL 2 suite. Inconsistent String Pattern with Disjoint Dataproperties -/

private def disjoint := Axiom.disjointDataProperties [] [q,p]
private def consequent := Axiom.subClassOf [] a (.dataSomeValuesFrom [p] abac)
private def member := Axiom.classAssertion [] a i
private def first := Axiom.dataPropertyAssertion [] q i (text "ab")
private def second := Axiom.dataPropertyAssertion [] q i (text "ac")
private def premise := [disjoint, first, second, consequent, member]

#guard check premise
#guard check [member, consequent, second, first, disjoint]
#guard !check [first, second, consequent, member]
#guard !check [disjoint, first, second, consequent]
#guard !check [disjoint, first, first, consequent, member]
#guard !check [disjoint, first, .dataPropertyAssertion [] q j (text "ac"), consequent, member]
#guard !check [disjoint, first, .dataPropertyAssertion [] r i (text "ac"), consequent, member]

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D) (laws : Pattern.Laws D)
include laws

theorem disjoint_inconsistent : ¬ Satisfiable v (fun a => a ∈ premise) :=
  sound v laws (by decide +kernel)

theorem duplicates_insufficient :
    ¬ Satisfiable v (fun a => a ∈ [minimum 3 (pattern "x|x|y")]) :=
  sound v laws (by decide +kernel)

#print axioms disjoint_inconsistent
#print axioms duplicates_insufficient

end L4Factoidal.OWL.PatternCheck.Tests
