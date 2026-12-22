/-
Paired consistency and positive entailment expectations for three
normative RDF/XML pairs from third_party/testing/owl/all.rdf. These
are transcriptions as RDF 2004 sets of statements after base resolution.
The cardinality literals retain both lexical form and datatype.

OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5. The argument
uses a required rdf:first edge, independently of the values of the
cardinality literals. It makes no assertion about Direct Semantics.
-/
import L4Factoidal.OWL.RdfBased.FirstOmission

namespace L4Factoidal.OWL.RdfBased.FirstOmission.LiteralTests
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)

variable {A : Type} {D : Rdf2004.Specification A}

/-! ## WebOnt-Restriction-006 (Proposed)

The premise uses rdf:ID, the conclusion references premises006#x
and premises006#p relative to Restriction/conclusions006. -/

private def x : WfIri := ⟨"http://www.w3.org/2002/03owlt/Restriction/premises006#x",rfl⟩
private def p : WfIri := ⟨"http://www.w3.org/2002/03owlt/Restriction/premises006#p",rfl⟩

def restrictionPremise : Graph2004 := fun t =>
  t = ⟨.iri x,rdfType,.iri owlThing⟩ ∨
  t = ⟨.iri p,rdfType,.iri owlObjectProperty⟩

/-- The second operand has the explicit type owl:Class. The document
spells out the declaration of p twice, yielding one triple. The list
cells introduced by rdf:parseType="Collection" have no type triples. -/
def restrictionGoal : Graph2004 := fun t =>
  t = ⟨.iri x,rdfType,.bnode "union"⟩ ∨
  t = ⟨.bnode "union",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "union",owlUnionOf,.bnode "head"⟩ ∨
  t = ⟨.bnode "head",rdfFirst,.bnode "some"⟩ ∨
  t = ⟨.bnode "head",rdfRest,.bnode "tail"⟩ ∨
  t = ⟨.bnode "tail",rdfFirst,.bnode "max"⟩ ∨
  t = ⟨.bnode "tail",rdfRest,.iri rdfNil⟩ ∨
  t = ⟨.bnode "some",rdfType,.iri owlRestriction⟩ ∨
  t = ⟨.bnode "some",owlOnProperty,.iri p⟩ ∨
  t = ⟨.bnode "some",owlSomeValuesFrom,.iri owlThing⟩ ∨
  t = ⟨.iri p,rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.bnode "max",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "max",owlOnProperty,.iri p⟩ ∨
  t = ⟨.bnode "max",owlMaxCardinality,.typed ⟨"0",xsdIntIri⟩⟩

variable (only : ∀ u d, D.map u = some d → u ∈ VocabularyTables.datatypeNames)
  (multiple : Bool)

include only in
theorem webOnt_Restriction_006 : ¬ JointExpectations D multiple restrictionPremise restrictionGoal := by
  apply incompatible (standard only)
  · rintro ⟨t,mem,names⟩
    rcases mem with rfl | rfl <;> revert names <;> decide +kernel
  · rintro _ ⟨t,mem,literal⟩
    rcases mem with rfl | rfl <;> contradiction
  · exact ⟨⟨.bnode "head",rdfFirst,.bnode "some"⟩,.inr (.inr (.inr (.inl rfl))),rfl⟩

/-! ## WebOnt-description-logic-901 (Approved) and -903 (Extracredit)

Both pairs use bases under description-logic/. In the premise, rdf:ID
and fragment references resolve against premises901 or premises903.
The conclusion uses the matching premisesNNN# relative references from
conclusions901 or conclusions903. The two anonymous ontology headers
belong to separate graph scopes. -/

private def name (number fragment : String) : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/description-logic/premises" ++ number ++ "#" ++ fragment,
    by simp [isIri,String.isEmpty]⟩

/-- The two owl:Class node elements for A repeat its declaration. -/
def dlPremise (number : String) : Graph2004 := fun t =>
  t = ⟨.bnode "premiseOntology",rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri (name number "r"),rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.iri (name number "p"),rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.iri (name number "p"),rdfsSubPropertyOf,.iri (name number "r")⟩ ∨
  t = ⟨.iri (name number "p"),rdfsRange,.iri (name number "A")⟩ ∨
  t = ⟨.iri (name number "A"),rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri (name number "q"),rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.iri (name number "q"),rdfsSubPropertyOf,.iri (name number "r")⟩ ∨
  t = ⟨.iri (name number "q"),rdfsRange,.iri (name number "B")⟩ ∨
  t = ⟨.iri (name number "B"),rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri (name number "A"),owlDisjointWith,.iri (name number "B")⟩

def dlGoal (number left right total : String) : Graph2004 := fun t =>
  t = ⟨.bnode "goalOntology",rdfType,.iri owlOntology⟩ ∨
  t = ⟨.bnode "intersection",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "intersection",owlIntersectionOf,.bnode "head"⟩ ∨
  t = ⟨.bnode "head",rdfFirst,.bnode "left"⟩ ∨
  t = ⟨.bnode "head",rdfRest,.bnode "tail"⟩ ∨
  t = ⟨.bnode "tail",rdfFirst,.bnode "right"⟩ ∨
  t = ⟨.bnode "tail",rdfRest,.iri rdfNil⟩ ∨
  t = ⟨.bnode "left",rdfType,.iri owlRestriction⟩ ∨
  t = ⟨.bnode "left",owlOnProperty,.iri (name number "p")⟩ ∨
  t = ⟨.iri (name number "p"),rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.bnode "left",owlMinCardinality,.typed ⟨left,xsdNonNegativeInteger⟩⟩ ∨
  t = ⟨.bnode "right",rdfType,.iri owlRestriction⟩ ∨
  t = ⟨.bnode "right",owlOnProperty,.iri (name number "q")⟩ ∨
  t = ⟨.iri (name number "q"),rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.bnode "right",owlMinCardinality,.typed ⟨right,xsdNonNegativeInteger⟩⟩ ∨
  t = ⟨.bnode "intersection",rdfsSubClassOf,.bnode "total"⟩ ∨
  t = ⟨.bnode "total",rdfType,.iri owlRestriction⟩ ∨
  t = ⟨.bnode "total",owlOnProperty,.iri (name number "r")⟩ ∨
  t = ⟨.iri (name number "r"),rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.bnode "total",owlMinCardinality,.typed ⟨total,xsdNonNegativeInteger⟩⟩

include only in
private theorem dlConflict (number left right total : String)
    (which : number = "901" ∨ number = "903") :
    ¬ JointExpectations D multiple (dlPremise number) (dlGoal number left right total) := by
  apply incompatible (standard only)
  · rintro ⟨t,mem,names⟩
    rcases which with rfl | rfl <;>
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        revert names <;> decide +kernel
  · rintro _ ⟨t,mem,literal⟩
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      contradiction
  · exact ⟨⟨.bnode "head",rdfFirst,.bnode "left"⟩,.inr (.inr (.inr (.inl rfl))),rfl⟩

include only in
theorem webOnt_description_logic_901 :
    ¬ JointExpectations D multiple (dlPremise "901") (dlGoal "901" "2" "3" "5") :=
  dlConflict only multiple _ _ _ _ (.inl rfl)

include only in
theorem webOnt_description_logic_903 :
    ¬ JointExpectations D multiple (dlPremise "903") (dlGoal "903" "200" "300" "500") :=
  dlConflict only multiple _ _ _ _ (.inr rfl)

#print axioms webOnt_Restriction_006
#print axioms webOnt_description_logic_901
#print axioms webOnt_description_logic_903
end L4Factoidal.OWL.RdfBased.FirstOmission.LiteralTests
