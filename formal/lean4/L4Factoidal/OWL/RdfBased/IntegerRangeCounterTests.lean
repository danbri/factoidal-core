/-
Controls for positive integer countermodels on complete premise
and nonconclusion graphs in the same RDF and tuple semantics.
-/
import L4Factoidal.OWL.RdfBased.IntegerRangeCounter

namespace L4Factoidal.OWL.RdfBased.IntegerRangeCounter.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck
open Model.Expanded (XmlPair)

private def p : WfIri := ⟨"http://www.w3.org/2002/03owlt/I5.8/premises007#p",rfl⟩
private def rng (d : WfIri) : Triple := ⟨.iri p,rdfsRange,.iri d⟩
private def decl : Triple := ⟨.iri p,rdfType,.iri owlDatatypeProperty⟩
private def header (b : BNodeId) : Triple := ⟨.bnode b,rdfType,.iri VocabularyTables.owlOntology⟩

-- WebOnt-I5.8-007. The description gives -1. The upper bound
-- provides a second witness, 256 ∈ short and 256 ∉ unsignedByte.
private def premise := [header "o",decl,rng xsdShort]
private def goal := [header "b",decl,rng xsdUnsignedByte]

#guard check premise goal
#guard check (premise.reverse ++ premise) (goal.reverse ++ goal)
#guard check [rng xsdUnsignedByte] [rng xsdByte]
#guard check [rng xsdShort,rng xsdUnsignedInt] [rng xsdUnsignedByte]
#guard check [rng xsdUnsignedInt] [rng xsdUnsignedShort]
#guard check [rng xsdInteger] [rng xsdUnsignedLong]
#guard check [rng xsdByte] [rng xsdNegativeInteger]
#guard check premise [rng xsdShort,rng xsdUnsignedByte]

-- All positive values fitting the premise fit this conclusion,
-- or no single proposed model handles all the source constraints.
#guard !check premise premise
#guard !check [rng xsdByte] [rng xsdUnsignedByte]
#guard !check [rng xsdByte,rng xsdShort] [rng xsdUnsignedByte]
#guard !check [rng xsdNonPositiveInteger] goal
#guard !check [rng xsdInteger] [rng xsdInteger]
#guard !check [rng xsdString] goal
#guard !check (⟨.iri p,p,.iri p⟩ :: premise) goal

-- Ground failure of a range assertion must survive all blank
-- assignments. Reject malformed names, literals and protected roles.
#guard !check premise []
#guard !check premise [⟨.bnode "p",rdfsRange,.iri xsdUnsignedByte⟩]
#guard !check premise [⟨.iri owlBottomDataProperty,rdfsRange,.iri xsdUnsignedByte⟩]
#guard !check premise [⟨.iri ⟨"urn:bad space",rfl⟩,rdfsRange,.iri xsdUnsignedByte⟩]
#guard !check (⟨.iri p,rdfsRange,.literal (Literal.string "short")⟩ :: premise) goal
#guard !check premise (⟨.iri p,p,.iri p⟩ :: goal)

theorem presentation (xs ys : List Triple) :
    check (xs.reverse ++ xs) (ys.reverse ++ ys) = check xs ys :=
  check_congr (by simp) (by simp)

theorem case007 {o : JointDatatypes.Options} (xml : XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool) :
    (¬ Rdf2004.Entails (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 premise (by decide +kernel)) (· = graph2004 goal (by decide +kernel))) ∧
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 goal (by decide +kernel)) := by
  have ok : check premise goal = true := by decide +kernel
  exact ⟨nonentailment xml tag r multiple (by decide +kernel) (by decide +kernel) ok,
    goal_consistent xml tag r multiple (by decide +kernel) ok⟩

#print axioms presentation
#print axioms case007
end L4Factoidal.OWL.RdfBased.IntegerRangeCounter.Tests
