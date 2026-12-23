/-
A family with an empty axiom closure. The only literal occurs in
a nested ontology annotation in the imported source.
-/
import L4Factoidal.OWL.JointFamilyProofs
import L4Factoidal.OWL.ProfileConditionsTests

namespace L4Factoidal.OWL.JointFamily.Tests
open L4Factoidal.RDF Struct Struct.Imports Struct.DL RdfBased.JointDatatypes Profiles

private def address : WfIri := ⟨"urn:dependency",rfl⟩
private def note : WfIri := ⟨nsRdfs ++ "comment",rfl⟩
private def yes : WfLiteral := ⟨⟨"true",xsdBoolean,none,none⟩,rfl⟩
private def bad : WfLiteral := ⟨⟨"yes",xsdBoolean,none,none⟩,rfl⟩
private def fr : WfLiteral := ⟨⟨"oui",rdfLangString,some "fr",none⟩,rfl⟩

private def doc (l : WfLiteral) : Bool → Ontology
  | false => { imports := [address] }
  | true => { iri := some address, annotations := [.mk [.mk [] note (.lit l)] note (.iri address)] }

private abbrev bundle := Profile.Tests.bundle

private def input (l : WfLiteral) : Reading :=
  ⟨{},[doc l false,doc l true],
    FamilySyntaxCheck.review false [false,true] List.mem_cons_self (doc l) (fun _ _ => {})⟩

private theorem valid (l : WfLiteral) : (input l).Valid (bundle l) false := by
  have same (i : Bool) : (bundle l).doc i = (doc l i).written := by cases i <;> rfl
  have all (i : Bool) : Closure (bundle l).edge false i := by
    cases i
    · exact .self
    · exact .step .self ⟨address,List.mem_cons_self,by rfl⟩
  have mem (i : Bool) : i ∈ [false,true] := by cases i <;> simp
  have empty (i : Bool) : ({} : Ontology).written.axioms = (bundle l).axiomSet i := by
    funext a
    apply propext
    constructor
    · intro h
      contradiction
    · rintro ⟨j,_,ha⟩
      cases j <;> contradiction
  refine ⟨FamilySyntaxCheck.review_spec (docs := doc l) (keys := [false,true])
    (closures := fun _ _ => {}) (fun i => iff_of_true (mem i) (all i)) (fun i _ => (same i).symm) ?_,
    ?_,empty false,?_⟩
  · intro i _
    exact congrArg (Structural.image Structural.axiomId) (empty i)
  · intro i _ j hj
    rw [same] at hj
    cases i
    · cases List.mem_singleton.mp hj
      exact ⟨true,by rfl⟩
    · contradiction
  · intro d
    constructor
    · rintro ⟨o,h,rfl⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨false,all false,rfl⟩
      · cases List.mem_singleton.mp h
        exact ⟨true,all true,rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨doc l i,by cases i <;> simp [input],(same i).symm⟩

#guard (Reading.standalone (doc yes false)).isNone
#guard (input yes).dl == .certified
#guard (input yes).profile .el == .excluded
#guard (input yes).profile .ql == .excluded
#guard (input yes).profile .rl == .certified
#guard JointFragments.check (input bad).logical
#guard (input bad).family.mandatory
#guard (input bad).dl == .pending
#guard (input bad).profile .el == .excluded
#guard (input bad).profile .rl == .pending
#guard (input fr).dl == .pending
#guard (input fr).annotations == [.langtag "fr"]

private theorem names (l : WfLiteral) :
    VocabularyCheck.annotationProperties (doc l true) = true := by
  apply (VocabularyCheck.annotationProperties_iff _).mpr
  rintro _ ⟨a,mem,rfl⟩
  cases List.mem_singleton.mp mem
  have allowed : Permitted .annotationProperty note :=
    (VocabularyCheck.permitted_iff _ _).mp (by decide +kernel)
  rw [Arity.allNodes_iff]
  refine ⟨allowed,?_⟩
  rintro _ ⟨a,mem,rfl⟩
  cases List.mem_singleton.mp mem
  rw [Arity.allNodes_iff]
  refine ⟨allowed,?_⟩
  rintro _ ⟨_,mem,_⟩
  contradiction

private theorem mandatory (l : WfLiteral) : (input l).family.mandatory = true := by
  simp only [input,FamilySyntaxCheck.Report.mandatory,FamilySyntaxCheck.review,
    List.all_cons,List.all_nil,names]
  simp only [FamilySyntaxCheck.Report.closures,FamilySyntaxCheck.Report.globals,doc,
    VocabularyCheck.header,ArityCheck.check]
  decide +kernel

private theorem needs (l : WfLiteral) : (input l).annotations =
    (JointScope.literalNeeds l).eraseDups.eraseDups := by
  simp [Reading.annotations,input,doc,JointAnnotationScope.requirements,JointAnnotationScope.tree,
    JointAnnotationScope.value]

/-- The boolean literal rules out EL and QL here even without axioms. -/
theorem profiles {o : Options} :
    Profile.rl.Conditions (bundle yes) (direct o) false ∧
    ¬Profile.el.Conditions (bundle yes) (direct o) false ∧
    ¬Profile.ql.Conditions (bundle yes) (direct o) false := by
  have validDL : (bundle yes).Conditions (direct o) false := by
    apply (valid yes).dl_of_met (mandatory yes)
    · intro r hr
      contradiction
    · rw [needs,show JointScope.literalNeeds yes = [] by decide +kernel]
      intro r hr
      contradiction
  have no : ¬LiteralAllowed (· ∈ elDatatypes) yes := by
    simp [LiteralAllowed,yes]
    decide +kernel
  simp only [bundle,Profile.Tests.membership_iff]
  refine ⟨⟨validDL,?_⟩,fun h => no h.2,fun h => no h.2⟩
  simp [LiteralAllowed,yes,Profile.Tests.supported]
  decide +kernel

/-- A client can supply a missing judgement separately. Pending is
compatible with a proof of all family conditions on this same map. -/
theorem with_tag (o : Options) (tag : o.tags.langtag "fr") :
    (bundle fr).Conditions (direct o) false := by
  apply (valid fr).dl_of_met (mandatory fr)
  · intro r hr
    contradiction
  · rw [needs,show JointScope.literalNeeds fr = [.langtag "fr"] by decide +kernel]
    exact (JointScope.met_single o).mpr tag

#print axioms profiles
#print axioms with_tag
end L4Factoidal.OWL.JointFamily.Tests
