/-
DL checks on the disambiguated enumeration example and independent
controls for the standalone mapping client. These tests begin with
written syntax or RDF triples. The catalogue replay tests the XML reader.
-/
import L4Factoidal.OWL.MappingFirstDLCheck
import L4Factoidal.OWL.MappingInputFailure
import L4Factoidal.OWL.MappingListTypeFailureCheck

namespace L4Factoidal.OWL.Mapping.FirstCheck.Tests
open L4Factoidal.RDF Struct Struct.Structural Struct.DL RdfBased.JointDatatypes

private def p : WfIri := ⟨"http://www.w3.org/2002/03owlt/oneOf/premises004#p",rfl⟩
private def i : WfIri := ⟨"http://www.w3.org/2002/03owlt/oneOf/premises004#i",rfl⟩
private def integer (s : String) : WfLiteral := ⟨⟨s,xsdInteger,none,none⟩,rfl⟩
private def decl : Axiom := .declaration [] .dataProperty p
private def member : Axiom := .classAssertion [] (.cls DS.thing) (.named i)
private def minOne : Axiom := .classAssertion [] (.dataMinCard 1 p none) (.named i)
private def enumerated (ls : List String) : Axiom :=
  .dataPropertyRange [] p (.oneOf (ls.map integer))
private def universal (ps : List WfIri) (ls : List String) (who : WfIri := i) : Axiom :=
  .classAssertion [] (.dataAllValuesFrom ps (.oneOf (ls.map integer))) (.named who)

private def premise : Ontology := { axioms :=
  [decl,member,minOne,enumerated ["1","2","3","4"],enumerated ["4","5","6"]] }
private def goal : Ontology := { axioms :=
  [decl,member,.dataPropertyAssertion [] p (.named i) (integer "4")] }

private theorem checked :
    DataEnumerationDL.check premise = true ∧ DataEnumerationDL.check goal = true := by
  decide +kernel

theorem documents (opt : Options) :
    ∀ o ∈ [premise,goal], SourceConditions (direct opt) o.written ∧
      ClosureConditions (image axiomId o.written.axioms) := by
  intro o mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact (DataEnumerationDL.check_sound checked.1 opt).2
  · exact (DataEnumerationDL.check_sound checked.2 opt).2

-- The range may present a single structural literal repeatedly. An
-- empty extension in a model is different from an empty written list.
#guard DataEnumerationDL.check { axioms := [decl,enumerated ["1","1"]] }
#guard DataEnumerationDL.check { axioms := premise.axioms.reverse ++ premise.axioms }
#guard !DataEnumerationDL.check { axioms := [decl,enumerated []] }
#guard !DataEnumerationDL.check { axioms := [decl,enumerated ["one"]] }
#guard !DataEnumerationDL.check { axioms := [minOne] }
#guard !DataEnumerationDL.check { axioms := [.declaration [] .dataProperty DS.topData] }
#guard !DataEnumerationDL.check { axioms := [.declaration [] .dataProperty rdfFirst] }
#guard !DataEnumerationDL.check { axioms := [.declaration [] .namedIndividual DS.thing] }
#guard !DataEnumerationDL.check { goal with versionIri := some p }
#guard !DataEnumerationDL.check { goal with imports := [p] }
#guard !DataEnumerationDL.check { goal with axioms := .declaration [] .objectProperty p :: goal.axioms }

-- The universal restriction needs exactly one property coordinate.
-- Duplicate literal identities do not make a nonempty range empty.
#guard DataEnumerationDL.check { axioms := [universal [p] ["1","1"],decl,minOne] }
#guard !DataEnumerationDL.check { axioms := [universal [p] ["1"]] }
#guard !DataEnumerationDL.check { axioms := [decl,universal [] ["1"]] }
#guard !DataEnumerationDL.check { axioms := [decl,universal [p,p] ["1"]] }
#guard !DataEnumerationDL.check { axioms := [decl,universal [p] []] }
#guard !DataEnumerationDL.check { axioms := [decl,universal [p] ["1","bad"]] }
#guard !DataEnumerationDL.check { axioms := [decl,universal [p] ["1"] rdfFirst] }

-- One typed list cell suffices to distinguish the Table 5 readings.
private def data (who : WfIri) : List Triple :=
  [typeTriple (.bnode "o") owlOntology,typeTriple (.iri p) owlDatatypeProperty,
   ⟨.iri p,rdfsRange,.bnode "range"⟩,typeTriple (.bnode "range") owlDataRange,
   ⟨.bnode "range",owlOneOf,.bnode "cell"⟩,typeTriple (.bnode "cell") rdfList,
   ⟨.bnode "cell",rdfFirst,.literal (integer "8")⟩,⟨.bnode "cell",rdfRest,.iri rdfNil⟩,
   typeTriple (.iri who) owlThing,⟨.iri who,rdfType,.bnode "r"⟩,typeTriple (.bnode "r") owlRestriction,
   ⟨.bnode "r",owlOnProperty,.iri p⟩,⟨.bnode "r",owlMinCardinality,.literal (integer "1")⟩]

private def conclusion (who : WfIri) (s : String) : List Triple :=
  [typeTriple (.bnode "goal") owlOntology,typeTriple (.iri p) owlDatatypeProperty,
   typeTriple (.iri who) owlThing,⟨.iri who,p,.literal (integer s)⟩]

#guard numericPairDL .anyObject (data i) (conclusion i "8")
#guard numericPairDL .anyObject ((data i).reverse ++ data i) (conclusion i "8").reverse
#guard !numericPairDL .iriOrBlank (data i) (conclusion i "8")
#guard !numericPairDL .anyObject (data i) (conclusion i "9")
#guard !numericPairDL .anyObject (⟨.bnode "o",owlImports,.iri i⟩ :: data i) (conclusion i "8")

-- Logical scope alone permits a reserved IRI as an individual.
-- §5.6.1 excludes this occurrence from OWL 2 DL.
#guard numericPair .anyObject (data rdfFirst) (conclusion rdfFirst "8")
#guard !numericPairDL .anyObject (data rdfFirst) (conclusion rdfFirst "8")

private theorem blocked : ListTypeFailureCheck.check (data i) = true := by
  decide +kernel

/-- In the narrow reading no population of this document can
supply a DL input, independently of the behaviour of the reader. -/
theorem narrow_excluded {Id V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (d : RdfInput Id) (found : d.fetch d.start = some (.ofList (data i))) (O : DS.Ontology) :
    ¬ FirstReading.DLInput .iriOrBlank d v O := by
  obtain ⟨absent,failure⟩ := (ListTypeFailureCheck.check_iff _).mp blocked
  have bad := RdfInput.PopulationFailure.of_list_type found absent failure
  intro input
  have dl := input.dl
  rw [FirstReading.document_iriOrBlank] at dl
  exact bad.no_dl D dl

/-- An accepted pair yields both Direct DL judgements on the same
axiom closures for all joint map parameters. Syntax and actual
retrieval are still required from the consumer. -/
theorem typed_pair {I : Profiles.Identification.Purpose → Type}
    (accepted : numericPairDL .anyObject (data i) (conclusion i "8") = true)
    (docs : ∀ role, RdfInput (I role)) (left : Supplied (docs .premise) (data i))
    (right : Supplied (docs .conclusion) (conclusion i "8")) :
    ∃ input, ∀ opt : Options,
      FirstReading.DLTask .anyObject (JointScope.vocab opt) .consistency docs input ∧
      FirstReading.DLTask .anyObject (JointScope.vocab opt) .positive docs input :=
  numericPairDL_tasks accepted docs left right

#print axioms narrow_excluded

#print axioms typed_pair
#print axioms documents
end L4Factoidal.OWL.Mapping.FirstCheck.Tests
