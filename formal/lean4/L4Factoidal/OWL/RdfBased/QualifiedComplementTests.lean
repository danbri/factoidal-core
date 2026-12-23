import L4Factoidal.OWL.RdfBased.QualifiedComplement
import L4Factoidal.OWL.RdfBased.MaximumNumerals

/-! The two graphs of New-Feature-ObjectQCR-002, transcribed from
third_party/testing/owl/all.rdf. Blank-node labels are local to each
graph. No correctness assumption about an RDF/XML reader is needed. -/
namespace L4Factoidal.OWL.RdfBased.QualifiedComplement
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)

namespace ObjectQCR002
variable {i : RDF.Interp} {p : Parameters i}

def fatherOf : WfIri := ⟨"http://example.org/fatherOf",rfl⟩
def peter : WfIri := ⟨"http://example.org/Peter",rfl⟩
def stewie : WfIri := ⟨"http://example.org/Stewie",rfl⟩
def meg : WfIri := ⟨"http://example.org/Meg",rfl⟩
def woman : WfIri := ⟨"http://example.org/Woman",rfl⟩

def premise : Graph2004 := fun t =>
  t = ⟨.bnode "ontology",rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri fatherOf,rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.iri woman,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri peter,fatherOf,.iri stewie⟩ ∨
  t = ⟨.iri peter,fatherOf,.iri meg⟩ ∨
  t = ⟨.iri meg,rdfType,.iri woman⟩ ∨
  t = ⟨.iri peter,rdfType,.bnode "restriction"⟩ ∨
  t = ⟨.bnode "restriction",rdfType,.iri owlRestriction⟩ ∨
  t = ⟨.bnode "restriction",owlOnProperty,.iri fatherOf⟩ ∨
  t = ⟨.bnode "restriction",owlMaxQualifiedCardinality,.typed ⟨"1",xsdNonNegativeInteger⟩⟩ ∨
  t = ⟨.bnode "restriction",owlOnClass,.iri woman⟩ ∨
  t = ⟨.iri stewie,owlDifferentFrom,.iri meg⟩

def conclusion : Graph2004 := fun t =>
  t = ⟨.bnode "ontology",rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri woman,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri stewie,rdfType,.bnode "complement"⟩ ∨
  t = ⟨.bnode "complement",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "complement",owlComplementOf,.iri woman⟩

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tags : String → Prop}
    {r : Reading} {multiple : Bool} {v : Vocabulary} {l : Assignment i}
    {e : JointDatatypes.Domain o → i.idom}
local notation "D" => JointDatatypes.rdf o iri tags r

/-- Under either RDF 2004 reading and either tuple setting, the
premise supplies the header and class declaration, and the vocabulary
covers the conclusion. One assignment must witness all five triples. -/
theorem witness_iff (sem : Rdf2004.Interpretation D multiple v l p e)
    (sat : Spec2004.Satisfies v l premise) :
    Spec2004.Satisfies v l conclusion ↔
      ∃ u, i.iext (i.iIri owlComplementOf) u (i.iIri woman) := by
  constructor
  · rintro ⟨_,a,holds⟩
    exact ⟨a "complement",(holds _ (.inr (.inr (.inr (.inr rfl))))).2⟩
  intro existsClass
  obtain ⟨cover,a,holds⟩ := sat
  simp only [Vocabulary.Covers,premise,or_imp,forall_and,forall_eq] at cover holds
  obtain ⟨header,_,cls,first,_,_,_,_,_,number,_,_⟩ := cover
  obtain ⟨ont,_,decl,left,right,member,inst,_,onP,maxEdge,onC,apart⟩ := holds
  have one : l.typed ⟨"1",xsdNonNegativeInteger⟩ = p.numbers.value 1 :=
    MaximumNumerals.sound sem number.2.2 (by decide +kernel)
  have limit : i.iext (i.iIri owlMaxQualifiedCardinality) (a "restriction") (p.numbers.value 1) := by
    rw [←one]
    exact maxEdge.2
  have assertion : TernaryDisjoint.Assertion i (i.iIri stewie) (i.iIri woman) :=
    (assertion_iff sem.tables inst.2 onP.2 limit onC.2 left.2 right.2 member.2 apart.2).mpr existsClass
  obtain ⟨u,typed,edge,mem⟩ := assertion
  let assign : BnodeAssignment i.idom := fun b => if b = "complement" then u else a "ontology"
  refine ⟨?_,assign,?_⟩
  · intro t hit
    rcases hit with rfl|rfl|rfl|rfl|rfl
    · exact header
    · exact cls
    · exact ⟨first.2.2,cls.2.1,trivial⟩
    · exact ⟨trivial,cls.2⟩
    · exact ⟨trivial,sem.names.1 owlComplementOf (by unfold Names.owl; decide +kernel),cls.1⟩
  · intro t hit
    rcases hit with rfl|rfl|rfl|rfl|rfl
    · exact ont
    · exact decl
    · exact ⟨decl.1,mem⟩
    · exact ⟨decl.1,typed⟩
    · exact ⟨sem.rdf.properties _ _ _ edge,edge⟩

/-- This criterion leaves premise consistency as a separate obligation.
It gives neither a model nor a countermodel by itself. -/
theorem entails_iff :
    Rdf2004.Entails D multiple (· = premise) (· = conclusion) ↔
    ∀ v (i : RDF.Interp) (l : Assignment i) p e,
      Rdf2004.Interpretation D multiple v l p e → Spec2004.Satisfies v l premise →
      ∃ u, i.iext (i.iIri owlComplementOf) u (i.iIri woman) := by
  constructor
  · intro ent v i l p e sem sat
    apply (witness_iff sem sat).mp
    exact ent v i l p e sem (by rintro _ rfl; exact sat) _ rfl
  · rintro all v i l p e sem sat _ rfl
    exact (witness_iff sem (sat _ rfl)).mpr (all v i l p e sem (sat _ rfl))

/-- The complement row of informative Table 8.2 suffices when
explicitly assumed for this interpretation. -/
theorem with_booleans (sem : Rdf2004.Interpretation D multiple v l p e)
    (extra : Comprehension.Booleans i) (sat : Spec2004.Satisfies v l premise) :
    Spec2004.Satisfies v l conclusion := by
  obtain ⟨a,holds⟩ := sat.2
  have decl : icext i (i.iIri woman) (i.iIri owlClass) :=
    (holds _ (.inr (.inr (.inl rfl)))).2
  exact (witness_iff sem sat).mpr
    (extra.complementOf _ ((sem.tables.vocabulary.classes.cls.2 _).mp decl))

end ObjectQCR002
#print axioms ObjectQCR002.witness_iff
#print axioms ObjectQCR002.entails_iff
#print axioms ObjectQCR002.with_booleans
end L4Factoidal.OWL.RdfBased.QualifiedComplement
