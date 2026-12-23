/-
New-Feature-ObjectQCR-002. Use the RDF 2004 graphs from the earlier
universal implication and explicitly connect them to the model checker.
-/
import L4Factoidal.OWL.RdfBased.QualifiedModel
import L4Factoidal.OWL.RdfBased.QualifiedComplementTests

namespace L4Factoidal.OWL.RdfBased.QualifiedModelCheck.Tests
open L4Factoidal.RDF Spec2004 RL
open QualifiedComplement.ObjectQCR002
open VocabularyTables (owlOntology)
open SharedRestrictionCheck (resourceOnly graph2004)

private def present {g : Graph2004} (ok : g.Projectable) (ts : List Statement)
    (same : ∀ s, s ∈ ts ↔ g s) :=
  ts.attach.map fun s => s.val.project (ok _ ((same _).mp s.property))

/-- Invariant.
Says: the finite presentation projects to the same graph set.
Does not say: list order contributes to graph identity. -/
private theorem projected {g : Graph2004} (ok : g.Projectable) (ts : List Statement)
    (same : ∀ s, s ∈ ts ↔ g s) :
    g.project ok = GraphDen.ofList (present ok ts same) := by
  apply GraphDen.ext
  intro t
  rw [Graph2004.mem_project_iff,GraphDen.mem_ofList,present,List.mem_map]
  exact ⟨fun ⟨s,mem,eq⟩ => ⟨⟨s,(same _).mpr mem⟩,List.mem_attach _ _,eq⟩,
    fun ⟨s,_,eq⟩ => ⟨s.val,(same _).mp s.property,eq⟩⟩

private def restrictions : List Statement :=
  [⟨.bnode "ontology",rdfType,.iri owlOntology⟩,
   ⟨.iri fatherOf,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri woman,rdfType,.iri owlClass⟩,
   ⟨.iri peter,fatherOf,.iri stewie⟩,
   ⟨.iri peter,fatherOf,.iri meg⟩,
   ⟨.iri meg,rdfType,.iri woman⟩,
   ⟨.iri peter,rdfType,.bnode "restriction"⟩,
   ⟨.bnode "restriction",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "restriction",owlOnProperty,.iri fatherOf⟩,
   ⟨.bnode "restriction",owlMaxQualifiedCardinality,.typed ⟨"1",xsdNonNegativeInteger⟩⟩,
   ⟨.bnode "restriction",owlOnClass,.iri woman⟩,
   ⟨.iri stewie,owlDifferentFrom,.iri meg⟩]

private def complement : List Statement :=
  [⟨.bnode "ontology",rdfType,.iri owlOntology⟩,
   ⟨.iri woman,rdfType,.iri owlClass⟩,
   ⟨.iri stewie,rdfType,.bnode "complement"⟩,
   ⟨.bnode "complement",rdfType,.iri owlClass⟩,
   ⟨.bnode "complement",owlComplementOf,.iri woman⟩]

/-- Invariant.
Says: every premise statement is projectable.
Does not say: projection preserves all RDF 2004 literal distinctions. -/
private theorem src : premise.Projectable := by
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    first | exact True.intro | exact (by decide +kernel : xsdNonNegativeInteger ≠ rdfLangString ∧
      xsdNonNegativeInteger ≠ rdfDirLangString)

/-- Invariant.
Says: every conclusion statement is projectable.
Does not say: every projected graph has a unique inverse. -/
private theorem dst : conclusion.Projectable := by
  rintro _ (rfl|rfl|rfl|rfl|rfl) <;> exact True.intro

/-- Invariant.
Says: the twelve statements present exactly the transcribed premise.
Does not say: An RDF/XML parser has been verified. -/
private theorem input : ∀ s, s ∈ restrictions ↔ premise s := by simp [restrictions,premise]
/-- Invariant.
Says: the five statements present exactly the transcribed conclusion.
Does not say: all serialisations have the same blank labels. -/
private theorem output : ∀ s, s ∈ complement ↔ conclusion s := by simp [complement,conclusion]

private def xs := present src restrictions input
private def ys := present dst complement output

#guard check xs
#guard counter xs ys
#guard counter (xs.reverse ++ xs) (ys.reverse ++ ys)
#guard !counter xs []
#guard !counter xs [⟨.iri stewie,owlDifferentFrom,.iri meg⟩]
#guard !counter xs [⟨.bnode "c",owlComplementOf,.iri owlThing⟩]
#guard !counter xs [⟨.bnode "c",owlComplementOf,.bnode "Woman"⟩]
#guard !check (⟨.iri stewie,rdfType,.iri woman⟩ :: xs)
#guard !check (⟨.iri meg,owlDifferentFrom,.iri meg⟩ :: xs)
#guard !check (⟨.bnode "restriction",owlMaxCardinality,
    .literal ⟨⟨"1",xsdNonNegativeInteger,none,none⟩,rfl⟩⟩ :: xs)
#guard !check (⟨.bnode "restriction",owlMaxQualifiedCardinality,
    .literal ⟨⟨"0",xsdNonNegativeInteger,none,none⟩,rfl⟩⟩ :: xs)
#guard !check []

/-- Bridge, OWL 2 RDF-Based Semantics Table 5.6.
Says: the RDF premise is consistent and the complement graph is unentailed.
Does not say: the corresponding Direct entailment fails. -/
theorem case002 {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    let d := JointDatatypes.rdf o AliasJoint.admitted (fun s => AliasProjection.language s = true) r
    Rdf2004.Consistent d multiple (· = premise) ∧
      ¬ Rdf2004.Entails d multiple (· = premise) (· = conclusion) := by
  have ok : counter xs ys = true := by decide +kernel
  have res : resourceOnly ys = true := by decide +kernel
  have eq : conclusion = graph2004 ys res :=
    AliasProjection.unique_project (ys := ys) (by decide +kernel) (projected dst complement output)
      (SharedRestrictionCheck.project_resource res)
  rw [eq]
  exact (counter_sound pair r multiple res ok).2 premise src (projected src restrictions input)

#print axioms projected
#print axioms case002
end L4Factoidal.OWL.RdfBased.QualifiedModelCheck.Tests
