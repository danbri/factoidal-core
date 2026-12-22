/-
Controls for the nominal encoding of clauses in OWL 2 Direct Semantics.
Each assertion concerns a single subject under a single interpretation.
-/
import L4Factoidal.OWL.NominalClauseClash

namespace L4Factoidal.OWL.NominalClauseClash.Tests
open L4Factoidal.RDF Struct

private def t : Individual := .named ⟨"urn:t", rfl⟩
private def f : Individual := .named ⟨"urn:f", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .anon "urn:a"
private def c : Individual := .named ⟨"urn:c", rfl⟩
private def d : Individual := .named ⟨"urn:d", rfl⟩
private def either : ClassExpr := .cls ⟨"urn:either", rfl⟩
private def other : ClassExpr := .cls ⟨"urn:other", rfl⟩
private def diff := Axiom.differentIndividuals []
private def ec := Axiom.equivalentClasses []
private def sub := Axiom.subClassOf []
private def claim (i : Individual) (is : List Individual) := Axiom.classAssertion [] (.oneOf is) i
private def lower := ec [either, .oneOf [t,f]]
private def ab := ec [either, .oneOf [a,b]]
private def cd := ec [.oneOf [c,d], either]
private def basis := [diff [t,f], lower, ab, cd]
private def first := [claim t [a,c], claim t [b,c], claim t [a,d]]
private def allFour := claim t [b,d] :: first

-- Each of the four choices for which individuals equal t leaves
-- one clause without a match. Omitting one clause permits a choice.
#guard check (basis ++ allFour)
#guard check (allFour.reverse ++ basis.reverse ++ basis)
#guard !check (basis ++ first)
#guard !check (claim f [b,d] :: basis ++ first)
#guard !check (claim t [a,b,d] :: basis ++ first)
#guard !check (lower :: ab :: cd :: allFour)
#guard !check (diff [t,t] :: lower :: ab :: cd :: allFour)
#guard !check (diff [t,f] :: ab :: cd :: allFour)
#guard !check (diff [t,f] :: lower :: cd :: allFour)
#guard !check (diff [t,f] :: lower :: ab :: ec [other, .oneOf [c,d]] :: allFour)

-- Inclusions suffice in the right directions. Neither order within
-- a pair nor repeating one of the operands changes its denotation.
private def two := sub (.oneOf [t,f]) either
private def upper := sub either (.oneOf [b,a,b])
#guard check (diff [f,t] :: two :: upper :: cd :: allFour)
#guard check (diff [t,f] :: ec [either, .oneOf [t,f], .oneOf [a,b], .oneOf [c,d]] :: allFour)
#guard !check (diff [f,t] :: sub either (.oneOf [t,f]) :: upper :: cd :: allFour)
#guard !check (diff [f,t] :: two :: sub (.oneOf [a,b]) either :: cd :: allFour)
#guard !check (diff [f,t] :: two :: sub either (.oneOf [a,b,c]) :: cd :: allFour)

-- An explicit inequality may be used directly. Different spellings
-- or different kinds of identifiers supply no semantic inequality.
#guard check (diff [b,a] :: diff [c,d] :: allFour)
#guard !check (diff [c,d] :: allFour)
#guard check [diff [a,b], claim t [a], claim t [b]]
#guard !check [claim t [a], claim t [b]]
#guard !check [diff [a,a], claim t [a]]
#guard !check [diff [a,b], claim t [a], claim f [b]]
#guard !check []
#guard !check basis

end L4Factoidal.OWL.NominalClauseClash.Tests
