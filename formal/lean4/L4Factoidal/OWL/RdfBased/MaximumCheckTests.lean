/-
W3C OWL 2 RDF-Based Semantics test suite, rdfbased-sem-restrict-
maxcard-inst-obj-{zero,one} and maxqcr-inst-obj-{zero,one}.
Check the positive entailment and consistency tasks for maximum
one with the same parameters. Maximum zero gives a contradiction.
-/
import L4Factoidal.OWL.RdfBased.MaximumModel
import L4Factoidal.OWL.ProfileEL
import L4Factoidal.OWL.ProfileQL
import L4Factoidal.OWL.ProfileMaximum

namespace L4Factoidal.OWL.RdfBased.MaximumCheck.Tests
open L4Factoidal.RDF RL

private def w : WfIri := ⟨"http://www.example.org#w",rfl⟩
private def z : WfIri := ⟨"http://www.example.org#z",rfl⟩
private def p : WfIri := ⟨"http://www.example.org#p",rfl⟩
private def c : WfIri := ⟨"http://www.example.org#c",rfl⟩
private def x : WfIri := ⟨"http://www.example.org#x",rfl⟩
private def x1 : WfIri := ⟨"http://www.example.org#x1",rfl⟩
private def x2 : WfIri := ⟨"http://www.example.org#x2",rfl⟩

private def num (s : String) : Term := .literal ⟨⟨s,xsdNonNegativeInteger,none,none⟩,rfl⟩
private def member : Triple := ⟨.iri w,rdfType,.iri z⟩
private def edge (a : WfIri) : Triple := ⟨.iri w,p,.iri a⟩
private def typeC (a : WfIri) : Triple := ⟨.iri a,rdfType,.iri c⟩
private def onP : Triple := ⟨.iri z,owlOnProperty,.iri p⟩
private def onC : Triple := ⟨.iri z,owlOnClass,.iri c⟩
private def bound (s : String) : Triple := ⟨.iri z,owlMaxCardinality,num s⟩
private def qbound (s : String) : Triple := ⟨.iri z,owlMaxQualifiedCardinality,num s⟩

private def zero := [member,edge x,bound "0",onP]
private def one := [member,edge x1,edge x2,bound "1",onP]
private def qzero := [member,edge x,typeC x,qbound "0",onP,onC]
private def qone := [member,edge x1,typeC x1,edge x2,typeC x2,qbound "1",onP,onC]
private def equal : Triple := ⟨.iri x1,owlSameAs,.iri x2⟩

#guard clash zero
#guard clash qzero
#guard consequence one [equal]
#guard consequence qone [equal]

-- One filler may occur twice. A positive bound still permits that filler.
#guard !clash (one ++ one)
#guard !clash qone
#guard !consequence [member,edge x1,edge x1,bound "1",onP] [equal]
#guard !consequence [member,edge x1,edge x2,bound "2",onP] [equal]
#guard !consequence one [equal,⟨.iri x1,owlSameAs,.iri x⟩]
#guard !consequence one [⟨.iri x1,owlDifferentFrom,.iri x2⟩]
#guard !consequence one []

-- The subject, predicate and restriction must agree across all the required facts.
#guard !clash [edge x,bound "0",onP]
#guard !clash [member,edge x,bound "0"]
#guard !clash [member,⟨.iri x,p,.iri w⟩,bound "0",onP]
#guard !consequence [member,edge x1,⟨.iri z,p,.iri x2⟩,bound "1",onP] [equal]
#guard !consequence [member,edge x1,⟨.iri w,c,.iri x2⟩,bound "1",onP] [equal]

-- Both fillers must have the indicated type for a qualified maximum.
#guard !clash [member,edge x,qbound "0",onP,onC]
#guard !clash [member,edge x,typeC x,qbound "0",onP]
#guard !consequence [member,edge x1,edge x2,typeC x1,qbound "1",onP,onC] [equal]
#guard !consequence [member,edge x1,edge x2,typeC x2,qbound "1",onP,onC] [equal]
#guard !consequence [member,edge x1,typeC x1,edge x2,⟨.iri x2,rdfType,.iri z⟩,
    qbound "1",onP,onC] [equal]

-- A single blank assignment must work across the restriction and its use.
private def blanks (r : BNodeId) : List Triple :=
  [⟨.bnode "a",rdfType,.bnode r⟩,⟨.bnode "a",p,.bnode "b"⟩,
   ⟨.bnode "b",rdfType,.bnode "class"⟩,⟨.bnode "r",owlMaxQualifiedCardinality,num "-0"⟩,
   ⟨.bnode "r",owlOnProperty,.iri p⟩,⟨.bnode "r",owlOnClass,.bnode "class"⟩]
#guard clash (blanks "r")
#guard !clash (blanks "other")

-- An unrelated bare string is compatible with either preimage, but
-- using a string for the numeral itself supplies no numeric evidence.
#guard consequence (⟨.iri w,c,.literal (Literal.string "1")⟩ :: one) [equal]
#guard !clash [member,edge x,⟨.iri z,owlMaxCardinality,.literal (Literal.string "0")⟩,onP]
#guard !clash (⟨.iri w,c,.tripleTerm (.iri w) p (.iri x)⟩ :: zero)
#guard !consequence (⟨.iri w,c,.literal ⟨⟨"a",rdfDirLangString,some "en",some .rtl⟩,rfl⟩⟩
    :: one) [equal]

theorem reorder (xs ys : List Triple) :
    clash (xs.reverse ++ xs) = clash xs ∧
    consequence (xs.reverse ++ xs) (ys ++ ys.reverse) = consequence xs ys := by
  have source : ∀ t, t ∈ xs.reverse ++ xs ↔ t ∈ xs := by simp
  have goal : ∀ t, t ∈ ys ++ ys.reverse ↔ t ∈ ys := by simp
  exact ⟨clash_congr source,consequence_congr source goal⟩

-- The property is interpreted as identity in this model. The aliases
-- for x1 and x2 need not preserve a claim of explicit difference.
#guard MaximumModelCheck.check one
#guard MaximumModelCheck.check qone
#guard MaximumModelCheck.check (one.reverse ++ one)
#guard MaximumModelCheck.check (qone ++ qone.reverse)
#guard MaximumModelCheck.check (equal :: one)
#guard MaximumModelCheck.check [member,edge x1,edge x2,bound "+01",onP]
#guard MaximumModelCheck.check [member,edge x1,edge x2,bound "2",onP]
#guard MaximumModelCheck.check [member,edge x1,edge x2,bound "1",bound "2",onP]
#guard !MaximumModelCheck.check (⟨.iri x1,owlDifferentFrom,.iri x2⟩ :: one)
#guard !MaximumModelCheck.check zero
#guard !MaximumModelCheck.check qzero
#guard !MaximumModelCheck.check [member,onP,bound "3"]
#guard !MaximumModelCheck.check [member,onP,bound "-1"]
#guard !MaximumModelCheck.check [member,onP,bound "1.0"]
#guard !MaximumModelCheck.check [member,onP,⟨.iri z,owlMaxCardinality,.literal (Literal.string "1")⟩]
#guard !MaximumModelCheck.check (⟨.iri z,p,num "1"⟩ :: one)
#guard !MaximumModelCheck.check (⟨.iri p,owlMaxCardinality,num "1"⟩ :: one)
#guard !MaximumModelCheck.check (⟨.iri z,rdfFirst,.iri c⟩ :: qone)
#guard !MaximumModelCheck.check []
#guard MaximumModelCheck.check
  [⟨.bnode "w",rdfType,.bnode "z"⟩,⟨.bnode "w",p,.bnode "x"⟩,
   ⟨.bnode "z",owlOnProperty,.iri p⟩,⟨.bnode "z",owlMaxCardinality,num "1"⟩]

open Spec2004
private def Positive (o : JointDatatypes.Options) (r : Reading) (multiple : Bool)
    (xs ys : List Triple) : Prop :=
  (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
  (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
  ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
  ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
    let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
    Rdf2004.ValidReading D multiple .positive (· = g) (· = h)

/-- These two positive answers have models of their premises.
The proof covers every pair of RDF 2004 readings of the transcriptions.
The catalogue replay exercises the parser separately. -/
theorem results {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    Positive o r multiple one [equal] ∧ Positive o r multiple qone [equal] := by
  have prove (xs : List Triple) (h : MaximumModelCheck.check xs = true ∧
      consequence xs [equal] = true) : Positive o r multiple xs [equal] :=
    MaximumModelCheck.paired xml r multiple h.1 h.2
  exact ⟨prove one (by decide +kernel),prove qone (by decide +kernel)⟩

/-! ## Consistency and grammar are separate questions

The catalogue case owl2-rl-invalid-leftside-maxcard asks both. The
graph and structural axiom below are transcribed separately. This
example does not derive the RDF-to-structural mapping. -/

private def op : WfIri := ⟨"http://owl2.test/rules#op",rfl⟩
private def sup : WfIri := ⟨"http://owl2.test/rules#C",rfl⟩

private def leftGraph : List Triple :=
  [⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩,
   ⟨.iri sup,rdfType,.iri owlClass⟩,
   ⟨.iri op,rdfType,.iri owlObjectProperty⟩,
   ⟨.bnode "z",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "z",rdfsSubClassOf,.iri sup⟩,
   ⟨.bnode "z",owlMaxCardinality,num "2"⟩,
   ⟨.bnode "z",owlOnProperty,.iri op⟩]

private def leftAxiom : Struct.Axiom :=
  .subClassOf [] (.maxCard 2 (.prop op) none) (.cls sup)

theorem profile_exclusions :
    ¬ Profiles.EL.AxiomOk leftAxiom ∧ ¬ Profiles.QL.AxiomOk leftAxiom ∧
    ¬ Profiles.RL.AxiomOk leftAxiom := by
  refine ⟨?_,?_,Profiles.Maximum.object_left [] 2 (.prop op) none (.cls sup)⟩
  all_goals
    intro h
    cases h with
    | subClassOf left _ => cases left

/-- Position matters even when the numerical bound in isolation
is in the RL grammar. Moving the bound two to the right still fails. -/
theorem rl_positions :
    ¬ Profiles.RL.Sub (.maxCard 1 (.prop op) none) ∧
    Profiles.RL.Super (.maxCard 1 (.prop op) none) ∧
    ¬ Profiles.RL.Super (.maxCard 2 (.prop op) none) := by
  refine ⟨?_, .maxCard (by decide) ?_ .none,?_⟩
  · intro h
    cases h
  · unfold Profiles.RL.OPE
    decide +kernel
  · exact fun h => (by decide : ¬ 2 ≤ 1)
      ((Profiles.Maximum.object_super_iff _ _ _).mp h).1

#guard MaximumModelCheck.check leftGraph

theorem consistent_outside_profiles {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList leftGraph) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList leftGraph →
      let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) :=
  MaximumModelCheck.sound xml r multiple (xs := leftGraph) (by decide +kernel)

#print axioms consistent_outside_profiles
#print axioms profile_exclusions
#print axioms rl_positions
#print axioms results
#print axioms reorder
end L4Factoidal.OWL.RdfBased.MaximumCheck.Tests
