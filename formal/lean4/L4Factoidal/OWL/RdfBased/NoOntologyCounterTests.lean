/-
WebOnt-Ontology-003 from the OWL 2 test suite, RDF/XML reading.
The non-conclusion mentions a blank node of type owl:Ontology.
The premise contains equivalent class declarations and instances.
-/
import L4Factoidal.OWL.RdfBased.NoOntologyCounter
import L4Factoidal.OWL.RdfBased.OntologyHeader

namespace L4Factoidal.OWL.RdfBased.NoOntologyCounter.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck
open Model.Expanded (XmlPair)
open VocabularyTables (owlOntology owlImports)

private def vehicle : WfIri := ⟨"http://www.w3.org/2002/03owlt/Ontology/premises003#Car",rfl⟩
private def synonym : WfIri := ⟨"http://www.w3.org/2002/03owlt/Ontology/premises003#Automobile",rfl⟩
private def car : WfIri := ⟨"http://www.w3.org/2002/03owlt/Ontology/premises003#car",rfl⟩
private def auto : WfIri := ⟨"http://www.w3.org/2002/03owlt/Ontology/premises003#auto",rfl⟩
private def typed (x u : WfIri) : Triple := ⟨.iri x,rdfType,.iri u⟩
private def anonymous (b : BNodeId) : Triple := ⟨.bnode b,rdfType,.iri owlOntology⟩

private def premise : List Triple :=
  [typed vehicle owlClass,typed synonym owlClass,
   ⟨.iri vehicle,owlEquivalentClass,.iri synonym⟩,
   typed car vehicle,typed car owlThing,
   typed auto synonym,typed auto owlThing]

private def consequences : List Triple :=
  [typed auto vehicle,typed auto owlThing,
   typed car synonym,typed car owlThing,
   typed vehicle owlClass,typed synonym owlClass]

private def goal := anonymous "ontology" :: consequences

#guard check premise goal
#guard check premise (anonymous "fresh" :: consequences)
#guard check (premise.reverse ++ premise) (goal.reverse ++ goal)
#guard check premise [typed auto owlOntology]
#guard check [] [anonymous "one",anonymous "two"]
#guard check [typed ⟨"urn:c",rfl⟩ owlClass] [anonymous "x"]
#guard check [⟨.bnode "x",rdfType,.iri vehicle⟩] [anonymous "x"]
#guard check [typed car owlObjectProperty] [anonymous "x"]
#guard !check premise consequences
#guard !check premise []
#guard !check (anonymous "present" :: premise) goal
#guard !check (typed auto owlOntology :: premise) goal
-- An ontology link forces instances even without any explicit header.
#guard !check [⟨.iri car,owlImports,.iri auto⟩] goal
#guard !check premise (typed auto owlNothing :: goal)
#guard !check (typed ⟨"urn:bad space",rfl⟩ vehicle :: premise) goal
#guard !check premise [typed ⟨"urn:bad space",rfl⟩ owlOntology]
#guard !check [⟨.iri auto,rdfType,.literal (Literal.string "v")⟩] goal
#guard !check premise [anonymous "h",⟨.iri auto,rdfType,.literal (Literal.string "v")⟩]

/-- Invariance.
Says: ordering and duplication in either presentation leave the result unchanged.
Does not say: merging blank nodes preserves the result. -/
theorem presentation (xs ys : List Triple) :
    check (xs.reverse ++ xs) (ys.reverse ++ ys) = check xs ys :=
  check_congr (by simp) (by simp)

/-- Negative test under the joint datatype assumptions.
Says: the premise fails to entail this goal and the goal has its own model.
Does not say: the RDF/XML parser always recovers the intended statements. -/
theorem case003 {o : JointDatatypes.Options} (xml : XmlPair o)
    (tag : String → Prop) (reading : Reading) (multiple : Bool) :
    (¬ Rdf2004.Entails (JointDatatypes.rdf o AliasJoint.admitted tag reading) multiple
      (· = graph2004 premise (by decide +kernel)) (· = graph2004 goal (by decide +kernel))) ∧
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag reading) multiple
      (· = graph2004 goal (by decide +kernel)) := by
  have ok : check premise goal = true := by decide +kernel
  exact ⟨nonentailment xml tag reading multiple (by decide +kernel) (by decide +kernel) ok,
    goal_consistent xml tag reading multiple (by decide +kernel) ok⟩

/-- Universal counterpart to the countermodel.
Says: every premise model satisfies the six other statements and satisfies the whole
goal exactly when an ontology instance exists in that model.
Does not say: this instance has to be named by an IRI in the premise. -/
theorem case003_iff {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
    {embed : A → i.idom} (sem : Rdf2004.Interpretation D multiple v l p embed)
    (sat : Spec2004.Satisfies v l (graph2004 premise (by decide +kernel))) :
    Spec2004.Satisfies v l (graph2004 consequences (by decide +kernel)) ∧
    (Spec2004.Satisfies v l (graph2004 goal (by decide +kernel)) ↔
      OntologyHeader.HasOntology i) := by
  have liftType (t : Statement) (s : Subject) (u : WfIri) :
      (∃ ok : t.o.Projectable, t.project ok = ⟨s,rdfType,.iri u⟩) ↔
        t = ⟨s,rdfType,.iri u⟩ := by
    constructor
    · rintro ⟨ok,eq⟩
      obtain ⟨a,q,o⟩ := t
      have obj := congrArg Triple.o eq
      change o.project ok = .iri u at obj
      cases o with
      | iri w =>
        change (⟨a,q,.iri w⟩ : Triple) = ⟨s,rdfType,.iri u⟩ at eq
        cases eq
        rfl
      | bnode | typed => contradiction
      | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
    · rintro rfl
      exact ⟨trivial,rfl⟩
  have body : graph2004 consequences (by decide +kernel) =
      OntologyHeader.typeTransfers vehicle synonym car auto := by
    apply Graph2004.ext
    intro t
    simp only [graph2004,consequences,typed,List.mem_cons,List.not_mem_nil,or_false,
      exists_or,liftType,OntologyHeader.typeTransfers]
  have full : graph2004 goal (by decide +kernel) =
      (OntologyHeader.anonymous "ontology").union
        (OntologyHeader.typeTransfers vehicle synonym car auto) := by
    apply Graph2004.ext
    intro t
    simp only [graph2004,goal,consequences,typed,anonymous,List.mem_cons,List.not_mem_nil,
      or_false,exists_or,liftType,Graph2004.union,Graph2004.singleton,
      OntologyHeader.anonymous,OntologyHeader.typeTransfers]
  have eq : graph2004 premise (by decide +kernel)
      ⟨.iri vehicle,owlEquivalentClass,.iri synonym⟩ := ⟨trivial,by decide +kernel⟩
  have left : graph2004 premise (by decide +kernel)
      ⟨.iri car,rdfType,.iri vehicle⟩ := ⟨trivial,by decide +kernel⟩
  have right : graph2004 premise (by decide +kernel)
      ⟨.iri auto,rdfType,.iri synonym⟩ := ⟨trivial,by decide +kernel⟩
  rw [body,full]
  exact ⟨OntologyHeader.equivalent sem sat eq left right,
    OntologyHeader.equivalent_with_header sem sat eq left right "ontology"⟩

#print axioms presentation
#print axioms case003
#print axioms case003_iff
end L4Factoidal.OWL.RdfBased.NoOntologyCounter.Tests
