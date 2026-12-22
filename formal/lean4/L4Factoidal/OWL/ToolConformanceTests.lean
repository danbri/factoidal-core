/-
Controls for both OWL 2 Recommendations. The RL/RDF recommendation for
a query concerns the profile of both documents and PR1. The checker
class alone cannot establish those conditions.
-/
import L4Factoidal.OWL.DirectQueryAnswers

namespace L4Factoidal.OWL.Conformance.Tests
open L4Factoidal.RDF

#guard OWL2Reference.firstBeforeXSD11.xsd true == .normative10
#guard OWL2Reference.firstBeforeXSD11.xsd false == .optionalInformative
#guard OWL2Reference.firstAfterXSD11.xsd false == .normative11
#guard OWL2Reference.second.xsd true == .normative11

example : Publication (fun _ : Bool => True) (· = true) (· = true) := fun _ _ h => h
example : ¬ Publication (fun _ : Bool => True) (· = true) (fun _ => False) :=
  fun h => h true trivial rfl

example (r o q p : Prop) : Query.shouldComplete .rl .rdfBased r o q p ↔ r ∧ o ∧ q ∧ p :=
  Iff.rfl
example : Query.shouldComplete .rl .direct False False False False := trivial
example : Query.shouldComplete .full .rdfBased False False False False := trivial
example : Query.shouldComplete .ql .rdfBased False False False False := trivial

-- An incomplete but sound result can satisfy all the recommendations
-- outside the RL/RDF guarantee. The warning still matters.
private def someAnswers (b : Bool) := b = true
private def noAnswers (_ : Bool) := False

example : Query.Recommendations .rl .rdfBased True True False True True True
    someAnswers noAnswers :=
  ⟨fun _ h => h.elim, fun h => h.2.2.1.elim, fun h => h⟩

example : ¬ Query.Recommendations .rl .rdfBased True True False True True False
    someAnswers noAnswers := fun h => h.2.2 trivial

example : ¬ Query.Recommendations .rl .rdfBased True True True True True True
    someAnswers noAnswers := fun h => h.2.1 ⟨trivial,trivial,trivial,trivial⟩ true rfl

example : ¬ Query.Recommendations .el .direct False False False False True True
    someAnswers noAnswers := fun h => h.2.1 trivial true rfl

-- Even outside the completeness recommendation an actual Unknown is
-- evidence of a possible Unknown. A silent run fails the warning clause.
example : ¬ Query.RunRecommendations .rl .rdfBased True True False True False False
    someAnswers (fun _ => True) (fun _ => .unknown) :=
  fun ok => Query.warned_of_unknown ok (t := false) trivial rfl

-- No unknowns among examined tuples cannot justify omitting an answer
-- outside the enumeration.
theorem omitted :
    CompleteOn (fun b : Bool => b = false) (fun _ => .definite false) ∧
    ¬ Query.Complete someAnswers
      (Query.Reported (fun b => b = false) (fun _ => .definite false)) :=
  ⟨fun _ _ => ⟨false,rfl⟩, fun h => Bool.false_ne_true (h true rfl).1.symm⟩

-- Substitution keeps object and literal variables in separate sorts.
-- It preserves repeated uses and direction even if the indices agree.
private def i : WfIri := ⟨"urn:i", rfl⟩
private def j : WfIri := ⟨"urn:j", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def l := Literal.string "i"
private def tuple : DS.BCQ.Tuple 2 1 := ⟨fun k => if k.val = 0 then i else j, fun _ => l⟩

example : DS.BCQ.Atom.subst tuple (.obj p (.var 0) (.var 0)) =
    .objectPropertyAssertion [] (.prop p) (.named i) (.named i) := rfl
example : DS.BCQ.Atom.subst tuple (.obj p (.var 1) (.var 0)) =
    .objectPropertyAssertion [] (.prop p) (.named j) (.named i) := rfl
example : DS.BCQ.Atom.subst tuple (.data p (.var 0) (.var 0)) =
    .dataPropertyAssertion [] p (.named i) l := rfl
example : DS.BCQ.Atom.subst tuple (.cls p (.individual (.anon "i"))) =
    .classAssertion [] (.cls p) (.anon "i") := rfl

#print axioms omitted
end L4Factoidal.OWL.Conformance.Tests
