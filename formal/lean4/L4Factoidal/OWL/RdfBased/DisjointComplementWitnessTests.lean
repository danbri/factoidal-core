import L4Factoidal.OWL.RdfBased.DisjointComplementCheckTests
import L4Factoidal.OWL.RdfBased.Comprehension
import L4Factoidal.OWL.RdfBased.TestInputs

/-! Pinpoint the missing existential witness in DisjointClasses-001.
There are models of both graphs together as well as countermodels
of the implication. The headers have graph-local blank nodes. -/
namespace L4Factoidal.OWL.RdfBased.DisjointComplementCheck.Tests
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)
open SharedRestrictionCheck (graph2004)

private theorem target_shape (t : Statement) : targetGraph t ↔
    t = ⟨.bnode "ontology",rdfType,.iri owlOntology⟩ ∨
    t = ⟨.iri girl,rdfType,.iri owlClass⟩ ∨
    t = ⟨.iri stewie,rdfType,.bnode "c"⟩ ∨
    t = ⟨.bnode "c",rdfType,.iri owlClass⟩ ∨
    t = ⟨.bnode "c",owlComplementOf,.iri girl⟩ := by
  obtain ⟨s,p,b⟩ := t
  cases b
  case plain l => obtain ⟨_,_ | _⟩ := l <;>
    simp [targetGraph,graph2004,conclusion,header,declared,Statement.project,Object.project]
  all_goals simp [targetGraph,graph2004,conclusion,header,declared,Statement.project,
    Object.project,Object.Projectable]

private theorem ontology_row : sourceGraph ⟨.bnode "ontology",rdfType,.iri owlOntology⟩ :=
  ⟨trivial,List.mem_cons_self ..⟩

private theorem girl_row : sourceGraph ⟨.iri girl,rdfType,.iri owlClass⟩ :=
  ⟨trivial,by simp [premise,declared,Statement.project,Object.project]⟩

private theorem disjoint_row : sourceGraph ⟨.iri boy,owlDisjointWith,.iri girl⟩ :=
  ⟨trivial,by simp [premise,Statement.project,Object.project]⟩

private theorem instance_row : sourceGraph ⟨.iri stewie,rdfType,.iri boy⟩ :=
  ⟨trivial,by simp [premise,Statement.project,Object.project]⟩

section Characterisation
variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {v : Vocabulary}
    {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {e : A → i.idom}

/-- Every model of the premise excludes Stewie from Girl. Satisfying
the conclusion requires exactly one more fact, that the complement of
Girl is represented by some class in the domain. -/
theorem witness_iff (sem : Rdf2004.Interpretation D multiple v l p e)
    (sat : Spec2004.Satisfies v l sourceGraph) :
    Spec2004.Satisfies v l targetGraph ↔
      ∃ z, i.iext (i.iIri owlComplementOf) z (i.iIri girl) := by
  constructor
  · rintro ⟨_,a,h⟩
    exact ⟨a "c",(h _ ((target_shape _).mpr (.inr (.inr (.inr (.inr rfl)))))).2⟩
  rintro ⟨z,hz⟩
  obtain ⟨covers,a,holds⟩ := sat
  have boyMember : icext i (i.iIri stewie) (i.iIri boy) := (holds _ instance_row).2
  have disjoint := (sem.tables.relations.disjointWith (i.iIri boy) (i.iIri girl)).mp
    (holds _ disjoint_row).2
  have excluded := disjoint.2.2 _ boyMember
  obtain ⟨hzClass,_,ext⟩ := (sem.tables.boolean.complementOf _ _).mp hz
  let assign : BnodeAssignment i.idom := fun b => if b = "c" then z else a "ontology"
  refine ⟨?_,assign,?_⟩
  · have head := covers _ ontology_row
    have cls := covers _ girl_row
    have instanceNames := covers _ instance_row
    intro t mem
    rcases (target_shape t).mp mem with rfl|rfl|rfl|rfl|rfl
    · exact head
    · exact cls
    · exact ⟨instanceNames.1,instanceNames.2.1,trivial⟩
    · exact ⟨trivial,cls.2⟩
    · exact ⟨trivial,sem.names.1 owlComplementOf (by unfold Names.owl; decide +kernel),cls.1⟩
  · have typeProp := (holds _ girl_row).1
    intro t mem
    rcases (target_shape t).mp mem with rfl|rfl|rfl|rfl|rfl
    · exact ⟨typeProp,(holds _ ontology_row).2⟩
    · exact ⟨typeProp,(holds _ girl_row).2⟩
    · exact ⟨typeProp,(ext _).mpr excluded⟩
    · exact ⟨typeProp,(sem.tables.vocabulary.classes.cls.2 _).mpr hzClass⟩
    · exact ⟨sem.rdf.properties _ _ _ hz,hz⟩

/-- The complement row of the informative Table 8.2 would supply
the witness. This implication assumes the extra condition explicitly. -/
theorem with_booleans (sem : Rdf2004.Interpretation D multiple v l p e)
    (extra : Comprehension.Booleans i) (sat : Spec2004.Satisfies v l sourceGraph) :
    Spec2004.Satisfies v l targetGraph := by
  obtain ⟨a,holds⟩ := sat.2
  exact (witness_iff sem sat).mpr (extra.complementOf _
    ((sem.tables.vocabulary.classes.cls.2 _).mp (holds _ girl_row).2))

end Characterisation

/-- A different model chooses the empty class for Girl and the
universal class for Boy. -/
private def alternative : AliasSearch.Plan :=
  ⟨fun u => if u == girl then owlNothing else owlThing,fun _ => owlThing⟩

private theorem represented {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    (empty : i.iIri girl = i.iIri owlNothing) :
    ∃ z, i.iext (i.iIri owlComplementOf) z (i.iIri girl) := by
  rw [empty]
  have full := h.vocabulary.classes.thing
  have none := h.vocabulary.classes.nothing
  exact ⟨_,(h.boolean.complementOf _ _).mpr
    ⟨full.1,none.1,fun x => ⟨fun _ => none.2 x,fun _ => full.2 x⟩⟩⟩

/-- A model of the two graphs at once, including all declarations
and both ontology headers. This also establishes that the conclusion
admits a model independently of the premise. -/
theorem together {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool) :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (fun g => g = sourceGraph ∨ g = targetGraph) := by
  have valid := AliasInput.valid
    (σ := (JointDatatypes.rdf o AliasJoint.admitted tag r).syntaxRules)
    (fun _ h => .inr h) (source checked) (names checked).1
  have accepted := verified checked
  simp only [DisjointModelCheck.check,Bool.and_eq_true] at accepted
  obtain ⟨_,base⟩ := Model.Expanded.interpretation o pair AliasJoint.admitted tag r
    AliasJoint.vocabulary (fun _ => Model.Expanded.nil) (fun _ => False)
    (fun _ h => h.elim) multiple
  have rest := AliasSearch.holdsExtended (plan := alternative) base.tables
    (AliasUniversal.resource (source checked)) (by decide +kernel)
  obtain ⟨q,sem,sat⟩ := AliasReduction.witness (plan := alternative) base
    (fun _ _ h => ((JointDatatypes.entry o AliasJoint.admitted tag r).mp h).1)
    (source checked) valid accepted.1.2 (AliasUniversal.restore _ _ _ rest)
  refine ⟨_,_,_,q,_,sem,?_⟩
  rintro g (rfl | rfl)
  · exact sat
  · exact (witness_iff sem sat).mpr (represented sem.tables rfl)

/-- The opposite label would meet both consistency obligations as
well as non-entailment. This is a statement about the interpreted
graphs. It does not change the positive label in the catalogue. -/
theorem polarities {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool) :
    let D := JointDatatypes.rdf o AliasJoint.admitted tag r
    ¬ Rdf2004.ValidReading D multiple .positive (· = sourceGraph) (· = targetGraph) ∧
      Rdf2004.ValidReading D multiple .negative (· = sourceGraph) (· = targetGraph) := by
  intro D
  have counter := disagreement pair tag r multiple
  obtain ⟨v,i,l,p,e,sem,sat⟩ := together pair tag r multiple
  refine ⟨fun h => counter (Rdf2004.valid_positive_iff.mp h).1,
    Rdf2004.valid_negative_iff.mpr ⟨counter,v,i,l,p,e,sem,?_⟩⟩
  rintro _ rfl
  exact sat _ (.inr rfl)

#print axioms polarities
#print axioms witness_iff
#print axioms with_booleans
#print axioms together
end L4Factoidal.OWL.RdfBased.DisjointComplementCheck.Tests
