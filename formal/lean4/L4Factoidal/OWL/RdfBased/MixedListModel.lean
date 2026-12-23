/-
A model of graphs using two-class collections, OWL 2 RDF-Based
Semantics (2012), Tables 5.2, 5.4 and 5.9. The finite ground facts
follow from the sequence and the table conditions. The joint datatype
interpretation supplies this sequence independently of a countermodel.
-/
import L4Factoidal.OWL.RdfBased.MixedListCheck
import L4Factoidal.OWL.RdfBased.ClassListConsistency
import L4Factoidal.OWL.RdfBased.TestInputs
import L4Factoidal.OWL.RdfBased.ComplementaryClasses

namespace L4Factoidal.OWL.RdfBased.MixedListCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

private theorem mixed_holds {i : RDF.Interp} (a : BnodeAssignment i.idom)
    (cls : VocabularyTables.Classes i) (b : BooleanTables i) (r : RelationTables i)
    (typed : icext i (i.iIri RDFS.rdfsDatatype) (i.iIri RDFS.rdfList))
    (first : i.iext (i.iIri rdfFirst) (i.iIri RDFS.rdfsDatatype) (i.iIri owlThing))
    (rest : i.iext (i.iIri rdfRest) (i.iIri RDFS.rdfsDatatype) (i.iIri owlTransitiveProperty))
    (base : GraphDen.HoldsAll i a (.ofList ClassListCheck.facts)) :
    GraphDen.HoldsAll i a (.ofList facts) := by
  let cs := [i.iIri owlThing,i.iIri owlNothing]
  have top := cls.thing
  have bot := cls.nothing
  have tail := base ⟨.iri owlTransitiveProperty,rdfFirst,.iri owlNothing⟩
    (by simp [ClassListCheck.facts,ClassListCheck.singleton])
  have last := base ⟨.iri owlTransitiveProperty,rdfRest,.iri rdfNil⟩
    (by simp [ClassListCheck.facts,ClassListCheck.singleton])
  have read : SeqIs i (i.iIri RDFS.rdfsDatatype) cs :=
    ⟨_,first,rest,i.iIri rdfNil,tail,last,rfl⟩
  have classes : ∀ c ∈ cs, icext i c (i.iIri RDFS.rdfsClass) := by
    intro c mem
    simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact top.1
    · exact bot.1
  have union (x : i.idom) : icext i x (i.iIri owlThing) ↔ ∃ c ∈ cs, icext i x c :=
    iff_of_true (top.2 x) ⟨_,List.mem_cons_self,top.2 x⟩
  have disjoint : RelationTables.DisjointClasses i cs :=
    RelationTables.disjoint_pair (i := i) (a := i.iIri owlThing) (b := i.iIri owlNothing)
      top.1 bot.1 (fun x _ hx => bot.2 x hx)
  intro t mem
  simp only [GraphDen.mem_ofList,facts,List.mem_append] at mem
  rcases mem with (mem | old) | old
  · simp only [mixed,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact typed
    · exact first
    · exact rest
    · exact (b.unionOf _ _ _ read).mpr ⟨top.1,classes,union⟩
    · exact (b.intersectionOf _ _ _ read).mpr ⟨bot.1,classes,fun x =>
        iff_of_false (bot.2 x) (fun all => bot.2 x (all _ (by simp [cs])))⟩
    · exact (r.disjointUnionOf _ _ _ read).mpr ⟨top.1,disjoint,union⟩
    · exact (b.complementOf _ _).mpr ⟨top.1,bot.1,fun x => iff_of_true (top.2 x) (bot.2 x)⟩
  · exact base t (by simp [ClassListCheck.facts,old])
  · exact base t (by simp [ClassListCheck.facts,old])

theorem sound {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll (ClassList.interp lit) a (.ofList facts) :=
  mixed_holds a (ClassList.vocabulary lit false).classes (ClassList.boolean lit)
    (ClassList.relations lit) (ClassList.universal lit _) (ClassList.mixed_first lit)
    (ClassList.mixed_rest lit) (ClassListCheck.sound lit a)

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs ys : List Triple}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (holds (sound _ _) ok)
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) :=
  consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok

/-- OWL 2 Conformance §3.1.2.2. The two models share a datatype map
and tuple setting. They may interpret the list vocabulary differently. -/
theorem valid_negative (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true)
    (counter : AliasJoint.counter xs ys = true) (ok : check ys = true) :
    Rdf2004.ValidReading (rdf o AliasJoint.admitted tag r) multiple .negative
      (· = graph2004 xs hx) (· = graph2004 ys hy) :=
  Rdf2004.valid_negative_iff.mpr ⟨AliasJoint.nonentailment pair tag r multiple hx hy counter,
    consistent pair tag r multiple hy ok⟩

#print axioms mixed_holds
#print axioms sound
#print axioms consistent_valid
#print axioms consistent
#print axioms valid_negative
end L4Factoidal.OWL.RdfBased.MixedListCheck
