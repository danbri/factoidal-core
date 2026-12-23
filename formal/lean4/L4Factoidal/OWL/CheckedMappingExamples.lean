/-
OWL 2 Mapping Table 5 and Direct Semantics §§2.4–2.5.
Transcriptions of the graphs of WebOnt-oneOf-004 in
third_party/testing/owl/all.rdf, lines 63183–63261. The seven literal
cells carry explicit rdf:List type statements. The two occurrences
of the value 4 are in different cells. These controls begin after
RDF/XML parsing and use fresh blank node labels.
-/
import L4Factoidal.OWL.CheckedSelection
import L4Factoidal.OWL.MappingFirstCheck
import L4Factoidal.OWL.MappingFirstTasks
import L4Factoidal.OWL.MappingListTypeFailureCheck
import L4Factoidal.OWL.NumericWitness
import L4Factoidal.OWL.EnumerationOverlapCheck
import L4Factoidal.OWL.AxiomAlignment
import L4Factoidal.OWL.MappingInputFailure
import L4Factoidal.RDF.Datatypes

namespace L4Factoidal.OWL.CheckedStructure.MappingExamples
open L4Factoidal.RDF Struct Mapping
open RdfBased.JointDatatypes (Options numeric)

private def p : WfIri := ⟨"http://www.w3.org/2002/03owlt/oneOf/premises004#p",rfl⟩
private def i : WfIri := ⟨"http://www.w3.org/2002/03owlt/oneOf/premises004#i",rfl⟩
private def integer (s : String) : WfLiteral := ⟨⟨s,xsdInteger,none,none⟩,rfl⟩

private def cell (id value : String) (tail : Term) : List Triple :=
  [typeTriple (.bnode id) rdfList,⟨.bnode id,rdfFirst,.literal (integer value)⟩,
   ⟨.bnode id,rdfRest,tail⟩]

private def enumeration (rangeId headId : String) : List Triple :=
  [⟨.iri p,rdfsRange,.bnode rangeId⟩,typeTriple (.bnode rangeId) owlDataRange,
   ⟨.bnode rangeId,owlOneOf,.bnode headId⟩]

private def premise (who : WfIri) : List Triple :=
  [typeTriple (.bnode "o") owlOntology,typeTriple (.iri p) owlDatatypeProperty] ++
  enumeration "left" "a" ++ cell "a" "1" (.bnode "b") ++ cell "b" "2" (.bnode "c") ++
  cell "c" "3" (.bnode "d") ++ cell "d" "4" (.iri rdfNil) ++
  enumeration "right" "e" ++ cell "e" "4" (.bnode "f") ++ cell "f" "5" (.bnode "g") ++
  cell "g" "6" (.iri rdfNil) ++
  [typeTriple (.iri who) owlThing,⟨.iri who,rdfType,.bnode "restriction"⟩,
   typeTriple (.bnode "restriction") owlRestriction,
   ⟨.bnode "restriction",owlOnProperty,.iri p⟩,
   ⟨.bnode "restriction",owlMinCardinality,.literal ⟨⟨"1",xsdInt,none,none⟩,rfl⟩⟩]

private def conclusion (who : WfIri) (value : String) : List Triple :=
  [typeTriple (.bnode "goal") owlOntology,typeTriple (.iri p) owlDatatypeProperty,
   typeTriple (.iri who) owlThing,⟨.iri who,p,.literal (integer value)⟩]

private def source (r : FirstReading) (ts : List Triple) : Option Source :=
  (FirstCheck.read r ts).bind Source.standalone

private def pair (r : FirstReading) (xs ys : List Triple) (cfg : Config := {}) : Review :=
  cfg.ask (source r xs) (some (source r ys))

/-- Set invariance.
Says: For fixed limits, policy and Table 5 reading, the whole
review depends only on the two RDF graphs.
Does not say: Different readings yield the same review. -/
theorem pair_congr (r : FirstReading) (cfg : Config) {xs xs' ys ys' : List Triple}
    (a : GraphDen.ofList xs = .ofList xs') (b : GraphDen.ofList ys = .ofList ys') :
    pair r xs ys cfg = pair r xs' ys' cfg := by
  unfold pair source
  rw [FirstCheck.read_congr r a,FirstCheck.read_congr r b]

#guard (premise i).length == 34
#guard (source .iriOrBlank (premise i)).isNone
#guard (source .iriOrBlank (conclusion i "4")).isSome
#guard pair .iriOrBlank (premise i) (conclusion i "4") == {}
#guard ({} : Config).ask (source .anyObject (premise i)) none == ⟨some true,none⟩
#guard (source .anyObject (premise i)).any fun a =>
  (source .anyObject (conclusion i "4")).any fun b =>
    a.accepts .universal && b.accepts .universal &&
    EnumerationOverlapCheck.check a.logical.axioms b.logical.axioms

-- Both the expected entailment and the separate premise model
-- must be returned. Check order, duplicate triples and a value alias.
#guard pair .anyObject (premise i) (conclusion i "4") == ⟨some true,some true⟩
#guard pair .anyObject ((premise i).reverse ++ premise i)
  ((conclusion i "4").reverse ++ conclusion i "4") == ⟨some true,some true⟩
#guard pair .anyObject (premise i) (conclusion i "04") == ⟨some true,some true⟩
#guard pair .anyObject (premise i) (conclusion i "4")
  { limits := { maxAxioms := 512, maxProposalTerms := 16384 } } == ⟨some true,some true⟩
#guard pair .anyObject (premise i) (conclusion i "4")
  { policy := .fragments } == ⟨some true,some true⟩

-- Changing the number gives a counterexample. Omitting the
-- conclusion header must leave the question open. A reserved IRI
-- as a named individual fails the separate DL source conditions.
#guard pair .anyObject (premise i) (conclusion i "5") == ⟨some false,some true⟩
#guard pair .anyObject ((premise i).reverse ++ premise i) (conclusion i "05") ==
  ⟨some false,some true⟩
#guard pair .anyObject (premise i) (conclusion i "4").tail == {}
#guard (source .anyObject (premise rdfFirst)).isSome
#guard pair .anyObject (premise rdfFirst) (conclusion rdfFirst "4") == {}
#guard (source .anyObject (⟨.bnode "o",owlImports,.iri i⟩ :: premise i)).isNone

/-- Exclusion.
Says: Under the narrow reading no axiom closure can make this
premise a DL input for any choice of vocabulary or datatype map.
Does not say: The graph is inconsistent under RDF-Based Semantics. -/
theorem narrow {Id V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (d : RdfInput Id) (found : d.fetch d.start = some (.ofList (premise i))) (O : DS.Ontology) :
    ¬ FirstReading.DLInput .iriOrBlank d v O := by
  have obstruction : ListTypeFailureCheck.check (premise i) = true := by decide +kernel
  obtain ⟨noImports,blocked⟩ := (ListTypeFailureCheck.check_iff _).mp obstruction
  have failure := RdfInput.PopulationFailure.of_list_type found noImports blocked
  intro input
  have dl := input.dl
  rw [FirstReading.document_iriOrBlank] at dl
  exact failure.no_dl D dl

private def common : List Axiom :=
  [.declaration [] .dataProperty p,.classAssertion [] (.cls DS.thing) (.named i)]

private def rangeOf (ls : List String) : Axiom :=
  .dataPropertyRange [] p (.oneOf (ls.map integer))

private def left : List Axiom := common ++
  [.classAssertion [] (.dataMinCard 1 p none) (.named i),
    rangeOf ["1","2","3","4"],rangeOf ["4","5","6"]]
private def edge (n : String) : Axiom := .dataPropertyAssertion [] p (.named i) (integer n)
private def right (n : String) : List Axiom := common ++ [edge n]

private def same (ts : List Triple) (xs : List Axiom) : Bool :=
  (source .anyObject ts).any fun s =>
    AxiomAlignment.check s.logical { axioms := xs } == .sameAxioms

#guard same (premise i) left
#guard same (conclusion i "4") (right "4")
#guard same (conclusion i "5") (right "5")

/-- Structural example.
Says: The two transcribed axiom sets are consistent and the first
entails the second on every joint datatype interpretation.
Does not say: The kernel parsed the XML or selected these axioms. -/
theorem positive (o : Options) :
    let v := JointScope.vocab o
    let a := fun x => x ∈ left
    let b := fun x => x ∈ right "4"
    DS.Satisfiable v a ∧ DS.Satisfiable v b ∧ DS.Entails v a b := by
  have model := NumericWitness.sound (JointScope.vocab o) (numeric o)
    (xs := left) (by decide +kernel)
  have proof := EnumerationOverlapCheck.sound (JointScope.vocab o) (numeric o)
    (xs := left) (ys := right "4") (by decide +kernel)
  exact ⟨model,Conformance.Task.satisfiable_of_entails _ model proof,proof⟩

/-- Counterexample.
Says: Replacing 4 with 5 keeps the conclusion consistent but loses
entailment. No anonymous assignment can change this named edge.
Does not say: Every negative answer follows from a range conflict. -/
theorem negative (o : Options) :
    let v := JointScope.vocab o
    let a := fun x => x ∈ left
    let b := fun x => x ∈ right "5"
    DS.Satisfiable v b ∧ ¬ DS.Entails v a b := by
  refine ⟨NumericWitness.sound (JointScope.vocab o) (numeric o)
    (xs := right "5") (by decide +kernel),?_⟩
  intro ent
  obtain ⟨U,W,J,σ,hp⟩ := (positive o).1
  obtain ⟨τ,hq⟩ := ent U W J ⟨σ,hp⟩
  have clash := NumericClashes.sound (JointScope.vocab o) (numeric o)
    (xs := edge "5" :: left) (by decide +kernel)
  refine clash ⟨U,W,J,σ,?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | mem
  · exact hq (edge "5") (List.mem_append_right common (by simp))
  · exact hp _ mem

#print axioms pair_congr
#print axioms narrow
#print axioms positive
#print axioms negative
end L4Factoidal.OWL.CheckedStructure.MappingExamples
