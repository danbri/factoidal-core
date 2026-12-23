/-
RDF/XML graph transcriptions from the OWL 2 RDF-Based tests
New-Feature-Keys-001, -003, -004, -005 and
rdfbased-sem-char-inversefunc-data. See third_party/testing/owl/all.rdf.
The catalogue replay checks parser output separately.
-/
import L4Factoidal.OWL.RdfBased.DataKeyModel
import L4Factoidal.OWL.RdfBased.ScopedKeyModel

namespace L4Factoidal.OWL.RdfBased.DataKeyCheck.Tests
open L4Factoidal.RDF Spec2004 RL

private def peter : Subject := .iri ⟨"http://example.org/Peter",rfl⟩
private def griffin : Subject := .iri ⟨"http://example.org/Peter_Griffin",rfl⟩
private def saint : Subject := .iri ⟨"http://example.org/StPeter",rfl⟩
private def ssn : WfIri := ⟨"http://example.org/hasSSN",rfl⟩
private def name : WfIri := ⟨"http://example.org/hasName",rfl⟩
private def family : WfIri := ⟨"http://example.org/GriffinFamilyMember",rfl⟩
private def header : Triple := ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩
private def key (c p : WfIri) : List Triple :=
  [header,⟨.iri p,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri c,owlHasKey,.bnode "key"⟩,⟨.bnode "key",rdfFirst,.iri p⟩,
   ⟨.bnode "key",rdfRest,.iri rdfNil⟩]
private def value (s : Subject) (p : WfIri) (text : String) : Triple :=
  ⟨s,p,.literal (Literal.string text)⟩

private def keys001 := key owlThing ssn ++
  [value peter ssn "123-45-6789",value griffin ssn "123-45-6789"]
-- Keys-004 has exactly the same premise as Keys-003.
private def keys003 := key family name ++
  [⟨.iri family,rdfType,.iri owlClass⟩,
   value peter name "Peter",⟨peter,rdfType,.iri family⟩,
   value griffin name "Peter",⟨griffin,rdfType,.iri family⟩,
   value saint name "Peter"]
private def keys005 := key family name ++
  [⟨.iri family,rdfType,.iri owlClass⟩,value peter name "Peter",
   value peter name "Kichwa-Tembo",⟨peter,rdfType,.iri family⟩]
private def merged : List Triple := [header,⟨peter,owlSameAs,griffin.toTerm⟩]

private def x : Subject := .iri ⟨"http://www.example.org#x1",rfl⟩
private def y : Subject := .iri ⟨"http://www.example.org#x2",rfl⟩
private def p : WfIri := ⟨"http://www.example.org#p",rfl⟩
private def inverse : List Triple :=
  [⟨.iri p,rdfType,.iri owlInverseFunctionalProperty⟩,⟨.iri p,rdfType,.iri owlDatatypeProperty⟩]
private def inverseData := inverse ++ [value x p "data",value y p "data"]
private def equal : List Triple := [⟨x,owlSameAs,y.toTerm⟩]

#guard check keys001
#guard check keys003
#guard check inverseData
-- Keys-005 has two names for one person. The key alone permits both.
#guard check keys005
#guard !check (⟨.iri name,rdfType,.iri owlFunctionalProperty⟩ :: keys005)
#guard check (keys003.reverse ++ keys003)
#guard check (⟨.bnode "key",rdfType,.iri RDFS.rdfList⟩ :: keys001)
#guard check (value (.bnode "person") p "data" :: inverseData)
#guard check (⟨x,p,.literal ⟨⟨"01",xsdInteger,none,none⟩,rfl⟩⟩ :: inverseData)
#guard SharedValueCheck.consequence keys001 merged
#guard SharedValueCheck.consequence keys003 merged
#guard SharedValueCheck.consequence inverseData equal

-- Keys-004 asks about a third person whose membership is not given.
-- Our consistency model identifies all three. The failed consequence
-- check alone gives no countermodel.
#guard !SharedValueCheck.consequence keys003 [header,⟨peter,owlSameAs,saint.toTerm⟩]
#guard SharedValueCheck.consequence (⟨saint,rdfType,.iri family⟩ :: keys003)
  [header,⟨peter,owlSameAs,saint.toTerm⟩]
private def different := inverse ++ [value x p "data",value y p "Data"]
#guard check different
#guard !SharedValueCheck.consequence different equal

-- Additional constraints cannot be discarded. A failed search leaves
-- consistency open unless another argument decides it.
#guard !check inverse
#guard !check (⟨x,owlDifferentFrom,y.toTerm⟩ :: inverseData)
#guard !check (⟨.iri p,rdfType,.iri owlFunctionalProperty⟩ :: inverseData)
#guard !check (value (.iri p) p "data" :: inverseData)
#guard !check (value (.bnode "key") ssn "123-45-6789" :: keys001)
#guard !check (⟨.bnode "key",rdfRest,.bnode "key"⟩ :: keys003)
#guard !check (⟨.bnode "key",rdfFirst,.iri owlBottomDataProperty⟩ :: keys001)
#guard !check (value x owlBottomDataProperty "data" :: inverseData)
#guard !check (⟨x,p,.literal ⟨⟨"bad",xsdInteger,none,none⟩,rfl⟩⟩ :: inverseData)
#guard !check (value x p "\x00" :: inverseData)
#guard !check (⟨x,p,.tripleTerm x p y.toTerm⟩ :: inverseData)
#guard !check (⟨.iri owlThing,owlEquivalentClass,.iri owlNothing⟩ :: keys003)

private def nonConclusion : List Triple := [header,⟨peter,owlSameAs,saint.toTerm⟩]

-- A different interpretation separates the person with no membership
-- assertion. Adding that assertion rules out this assignment.
#guard ScopedKeyCheck.counter keys003 nonConclusion
#guard ScopedKeyCheck.counter (keys003.reverse ++ keys003) nonConclusion.reverse
#guard ScopedKeyCheck.counter keys003 [⟨saint,owlSameAs,peter.toTerm⟩]
#guard !ScopedKeyCheck.counter keys003 merged
#guard !ScopedKeyCheck.counter keys003 [⟨peter,owlSameAs,.bnode "stranger"⟩]
#guard !ScopedKeyCheck.counter keys003 [⟨.bnode "key",owlSameAs,saint.toTerm⟩]
#guard !ScopedKeyCheck.counter keys003 (⟨peter,owlDifferentFrom,saint.toTerm⟩ :: nonConclusion)
#guard !ScopedKeyCheck.counter (⟨saint,rdfType,.iri family⟩ :: keys003) nonConclusion
#guard !ScopedKeyCheck.counter (⟨peter,owlSameAs,saint.toTerm⟩ :: keys003) nonConclusion

/-- Keys-004 requires both a countermodel and a model of the
non-conclusion under the same interpretation parameters. -/
theorem local_key {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList keys003) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList nonConclusion) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList keys003 →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList nonConclusion →
      let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .negative (· = g) (· = h) :=
  ScopedKeyCheck.counter_sound xml r multiple (xs := keys003) (ys := nonConclusion)
    (by decide +kernel)

private def Positive (o : JointDatatypes.Options) (r : Reading) (multiple : Bool)
    (xs ys : List Triple) : Prop :=
  (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
  (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
  ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
  ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
    let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
    Rdf2004.ValidReading D multiple .positive (· = g) (· = h)

/-- Examples of non-vacuous entailment.
Says: the three graph pairs have RDF 2004 preimages and meet the
positive test conditions for every combination of those readings.
Does not say: the same inputs are legal OWL 2 DL ontologies. -/
theorem results {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    Positive o r multiple keys001 merged ∧ Positive o r multiple keys003 merged ∧
    Positive o r multiple inverseData equal := by
  have pair (xs ys : List Triple)
      (ok : check xs = true ∧ SharedValueCheck.consequence xs ys = true) :
      Positive o r multiple xs ys := paired xml r multiple ok.1 ok.2
  exact ⟨pair keys001 merged (by decide +kernel),
    pair keys003 merged (by decide +kernel),pair inverseData equal (by decide +kernel)⟩

/-- Example of consistency.
Says: both asserted names in Keys-005 are satisfied in a single model
for each RDF 2004 preimage of the graph.
Does not say: a key requires its properties to be functional. -/
theorem two_names {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) {g : Graph2004} {pg : g.Projectable}
    (eq : g.project pg = .ofList keys005) :
    let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
    Rdf2004.Consistent D multiple (· = g) :=
  ((sound xml r multiple (xs := keys005) (by decide +kernel)).2 g pg eq).2

#print axioms local_key
#print axioms two_names
#print axioms results
end L4Factoidal.OWL.RdfBased.DataKeyCheck.Tests
