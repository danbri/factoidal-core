/-
WebOnt-description-logic-902 and -904. The premise concerns
properties with disjoint ranges. The negative tests additionally
require consistency of the graph describing larger bounds.
-/
import L4Factoidal.OWL.RdfBased.MinimumModel
import L4Factoidal.OWL.ProfileEL
import L4Factoidal.OWL.ProfileQL
import L4Factoidal.OWL.ProfileMinimum

namespace L4Factoidal.OWL.RdfBased.MinimumModelCheck.Tests
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)

private structure Names where
  p : WfIri
  q : WfIri
  r : WfIri
  a : WfIri
  b : WfIri

private def names902 : Names :=
  ⟨⟨"http://www.w3.org/2002/03owlt/description-logic/premises902#p",rfl⟩,
   ⟨"http://www.w3.org/2002/03owlt/description-logic/premises902#q",rfl⟩,
   ⟨"http://www.w3.org/2002/03owlt/description-logic/premises902#r",rfl⟩,
   ⟨"http://www.w3.org/2002/03owlt/description-logic/premises902#A",rfl⟩,
   ⟨"http://www.w3.org/2002/03owlt/description-logic/premises902#B",rfl⟩⟩

private def names904 : Names :=
  ⟨⟨"http://www.w3.org/2002/03owlt/description-logic/premises904#p",rfl⟩,
   ⟨"http://www.w3.org/2002/03owlt/description-logic/premises904#q",rfl⟩,
   ⟨"http://www.w3.org/2002/03owlt/description-logic/premises904#r",rfl⟩,
   ⟨"http://www.w3.org/2002/03owlt/description-logic/premises904#A",rfl⟩,
   ⟨"http://www.w3.org/2002/03owlt/description-logic/premises904#B",rfl⟩⟩

private def header : Triple := ⟨.bnode "ontology",rdfType,.iri owlOntology⟩

private def source (u : Names) : List Triple :=
  [header, ⟨.iri u.r,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri u.p,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri u.q,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri u.p,rdfsSubPropertyOf,.iri u.r⟩,
   ⟨.iri u.q,rdfsSubPropertyOf,.iri u.r⟩,
   ⟨.iri u.p,rdfsRange,.iri u.a⟩,
   ⟨.iri u.q,rdfsRange,.iri u.b⟩,
   ⟨.iri u.a,rdfType,.iri owlClass⟩,
   ⟨.iri u.b,rdfType,.iri owlClass⟩,
   ⟨.iri u.a,owlDisjointWith,.iri u.b⟩]

private def num (s : String) : Term := .literal ⟨⟨s,xsdNonNegativeInteger,none,none⟩,rfl⟩

private def restriction (prop : WfIri) (k value : String) : List Triple :=
  [⟨.bnode k,rdfType,.iri owlRestriction⟩,
   ⟨.bnode k,owlOnProperty,.iri prop⟩,
   ⟨.iri prop,rdfType,.iri owlObjectProperty⟩,
   ⟨.bnode k,owlMinCardinality,num value⟩]

private def target (u : Names) (a b c : String) : List Triple :=
  [header, ⟨.bnode "z",rdfType,.iri owlClass⟩,
   ⟨.bnode "z",owlIntersectionOf,.bnode "head"⟩,
   ⟨.bnode "head",rdfFirst,.bnode "p"⟩,
   ⟨.bnode "head",rdfRest,.bnode "tail"⟩,
   ⟨.bnode "tail",rdfFirst,.bnode "q"⟩,
   ⟨.bnode "tail",rdfRest,.iri rdfNil⟩,
   ⟨.bnode "z",rdfsSubClassOf,.bnode "r"⟩] ++
  restriction u.p "p" a ++ restriction u.q "q" b ++ restriction u.r "r" c

private def small := target names902 "2" "3" "6"
private def large := target names904 "200" "300" "600"

#guard check small
#guard check (large.reverse ++ large)
#guard check (target names904 "-0" "+002" "10000000000000000000000")
#guard !check (target names902 "2" "-1" "6")
#guard !check (target names902 "2" "3.0" "6")
#guard !check (⟨.bnode "r",owlMinCardinality,.literal (Literal.string "6")⟩ :: small)
#guard !check (⟨.bnode "r",owlMinCardinality,.literal ⟨⟨"1.5",xsdDecimal,none,none⟩,rfl⟩⟩ :: small)
#guard !check (⟨.bnode "tail",rdfRest,.bnode "head"⟩ :: large)
#guard !check (⟨.bnode "head",owlMinCardinality,num "2"⟩ :: small)
#guard !check (⟨.bnode "p",owlMaxCardinality,num "2"⟩ :: small)
#guard !check (⟨.iri names902.p,owlMinCardinality,num "2"⟩ :: small)
#guard !check []
#guard AliasJoint.projectedCounter (source names902) small
#guard AliasJoint.projectedCounter (source names904) large

private def Negative (o : JointDatatypes.Options) (r : Reading) (multiple : Bool)
    (xs ys : List Triple) : Prop :=
  (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
  (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
  ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
  ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
    let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
    Rdf2004.ValidReading D multiple .negative (· = g) (· = h)

/-- A concrete premise assignment avoids reducing the heuristic
search inside the kernel. Each role is empty and both ranges are
empty. Sharing a denotation for A and B respects disjointness. -/
private def emptyRanges (u : Names) : AliasSearch.Plan :=
  ⟨fun k => if k == u.a || k == u.b then owlNothing else owlBottomDataProperty,
   fun _ => owlThing⟩

private theorem negative {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) (u : Names) (ys : List Triple)
    (hx : SharedRestrictionCheck.resourceOnly (source u) = true)
    (src : AliasProjection.supported (source u) = true)
    (names : (source u).all AliasInput.names = true)
    (accepted : AliasSearch.acceptsExtended (emptyRanges u) (AliasUniversal.residual (source u)) = true)
    (omits : FirstOmission.check (source u) ys = true) (ok : check ys = true) :
    Negative o r multiple (source u) ys := by
  refine paired_of_consistent pair r multiple hx src ?_ omits ok
  let tag := fun t => AliasProjection.language t = true
  have valid := AliasInput.valid
    (σ := (JointDatatypes.rdf o AliasJoint.admitted tag r).syntaxRules) (fun _ h => .inr h) hx names
  obtain ⟨_,base⟩ := Model.Expanded.interpretation o pair AliasJoint.admitted tag r
    AliasJoint.vocabulary (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  have rest := AliasSearch.holdsExtended base.tables (AliasUniversal.resource hx) accepted
  exact AliasReduction.of_assignment (plan := emptyRanges u) base
    (fun _ _ h => ((JointDatatypes.entry o AliasJoint.admitted tag r).mp h).1) hx valid
    (Bool.and_eq_true_iff.mp omits).1 (AliasUniversal.restore _ _ _ rest)

theorem both {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    Negative o r multiple (source names902) small ∧ Negative o r multiple (source names904) large := by
  constructor <;> apply negative pair <;> decide +kernel

/-! ## owl2-rl-valid-mincard

The catalogue identifier and the IRI use different labels. Check
the graph and the structural axiom independently. The transcription
does not prove the RDF-to-structural mapping. -/

private def op : WfIri := ⟨"http://owl2.test/rules#OP",rfl⟩
private def sub : WfIri := ⟨"http://owl2.test/rules#C",rfl⟩
private def ind : WfIri := ⟨"http://owl2.test/rules#c",rfl⟩
private def ont : WfIri := ⟨"http://org.semanticweb.ontologies/Ontology1232054810511161000",rfl⟩

private def rightGraph : List Triple :=
  [⟨.iri ont,rdfType,.iri owlOntology⟩,
   ⟨.iri sub,rdfType,.iri owlClass⟩,
   ⟨.iri sub,rdfsSubClassOf,.bnode "z"⟩,
   ⟨.bnode "z",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "z",owlMinCardinality,num "1"⟩,
   ⟨.bnode "z",owlOnProperty,.iri op⟩,
   ⟨.iri op,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri ind,rdfType,.iri sub⟩,
   ⟨.iri ind,rdfType,.iri owlThing⟩]

private def rightAxiom : Struct.Axiom :=
  .subClassOf [] (.cls sub) (.minCard 1 (.prop op) none)

theorem profile_exclusions :
    ¬ Profiles.EL.AxiomOk rightAxiom ∧ ¬ Profiles.QL.AxiomOk rightAxiom ∧
    ¬ Profiles.RL.AxiomOk rightAxiom := by
  refine ⟨?_,?_,Profiles.Minimum.object_right [] (.cls sub) 1 (.prop op) none⟩
  all_goals
    intro h
    cases h with
    | subClassOf _ right => cases right

#guard check rightGraph

theorem consistent_outside_profiles {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList rightGraph) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList rightGraph →
      let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) :=
  sound xml r multiple (xs := rightGraph) (by decide +kernel)

#print axioms consistent_outside_profiles
#print axioms profile_exclusions
#print axioms both
end L4Factoidal.OWL.RdfBased.MinimumModelCheck.Tests
