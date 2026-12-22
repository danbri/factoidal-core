/-
Positive graph implications for two Proposed WebOnt pairs from
third_party/testing/owl/all.rdf. Each needs extra comprehension
hypotheses from the informative OWL 2 RDF-Based appendix, Tables
8.1–8.2. Neither theorem asserts consistency of the hypotheses.
-/
import L4Factoidal.OWL.RdfBased.Comprehension
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Comprehension.PairTests
open L4Factoidal.RDF Spec2004 RL

def classPremiseFor (x c : WfIri) : Graph2004 := fun t =>
  t = ⟨.iri x,rdfType,.iri owlThing⟩ ∨
  t = ⟨.iri c,rdfType,.iri owlClass⟩

/-- The second operand is explicitly typed rdfs:Class. Both examples
use rdf:parseType="Collection", which contributes first/rest links. -/
def classGoalFor (x c : WfIri) : Graph2004 := fun t =>
  t = ⟨.iri x,rdfType,.bnode "union"⟩ ∨
  t = ⟨.bnode "union",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "union",owlUnionOf,.bnode "head"⟩ ∨
  t = ⟨.bnode "head",rdfFirst,.iri c⟩ ∨
  t = ⟨.bnode "head",rdfRest,.bnode "tail"⟩ ∨
  t = ⟨.bnode "tail",rdfFirst,.bnode "complement"⟩ ∨
  t = ⟨.bnode "tail",rdfRest,.iri rdfNil⟩ ∨
  t = ⟨.iri c,rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "complement",rdfType,.iri RDFS.rdfsClass⟩ ∨
  t = ⟨.bnode "complement",owlComplementOf,.iri c⟩

def rangePremiseFor (q a b : WfIri) : Graph2004 := fun t =>
  t = ⟨.iri q,rdfType,.iri RDFS.rdfProperty⟩ ∨
  t = ⟨.iri q,rdfsRange,.iri a⟩ ∨
  t = ⟨.iri q,rdfsRange,.iri b⟩

def rangeGoalFor (q a b : WfIri) : Graph2004 := fun t =>
  t = ⟨.iri q,rdfType,.iri RDFS.rdfProperty⟩ ∨
  t = ⟨.iri q,rdfsRange,.bnode "intersection"⟩ ∨
  t = ⟨.bnode "intersection",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "intersection",owlIntersectionOf,.bnode "head"⟩ ∨
  t = ⟨.bnode "head",rdfFirst,.iri a⟩ ∨
  t = ⟨.bnode "head",rdfRest,.bnode "tail"⟩ ∨
  t = ⟨.bnode "tail",rdfFirst,.iri b⟩ ∨
  t = ⟨.bnode "tail",rdfRest,.iri rdfNil⟩

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
  {i : RDF.Interp} {v : Vocabulary} {l : Assignment i} {p : Parameters i} {embed : A → i.idom}

private theorem pair_edges {s a b : i.idom} (read : SeqIs i s [a,b]) :
    ∃ t, i.iext (i.iIri rdfFirst) s a ∧ i.iext (i.iIri rdfRest) s t ∧
      i.iext (i.iIri rdfFirst) t b ∧ i.iext (i.iIri rdfRest) t (i.iIri rdfNil) := by
  simp only [SeqIs] at read
  obtain ⟨t,first,rest,_,second,last,rfl⟩ := read
  exact ⟨t,first,rest,second,last⟩

/-- Table 8.2 supplies the complement and Table 8.1 the two cells.
By Table 5.4 the existing owl:Thing resource itself witnesses the
union, as every individual belongs to the class or its complement. -/
theorem class_graph (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (bools : Booleans i) {x c : WfIri}
    (sat : Spec2004.Satisfies v l (classPremiseFor x c)) :
    Spec2004.Satisfies v l (classGoalFor x c) := by
  obtain ⟨names,_,holds⟩ := sat
  have nx := names _ (.inl rfl)
  have nc := names _ (.inr rfl)
  have tx := holds _ (.inl rfl)
  have tc := holds _ (.inr rfl)
  have cls := sem.tables.vocabulary.classes.cls.2
  have thing := sem.tables.vocabulary.classes.thing
  have hc := (cls (i.iIri c)).mp tc.2
  obtain ⟨neg,comp⟩ := bools.complementOf _ hc
  obtain ⟨hn,_,ext⟩ := (sem.tables.boolean.complementOf _ _).mp comp
  obtain ⟨s,read⟩ := seq [i.iIri c,neg]
  have union : i.iext (i.iIri owlUnionOf) (i.iIri owlThing) s := by
    apply (sem.tables.boolean.unionOf _ _ _ read).mpr
    refine ⟨thing.1,by simp [hc,hn],fun y => ⟨fun _ => ?_,fun _ => thing.2 y⟩⟩
    by_cases hy : icext i y (i.iIri c)
    · exact ⟨_,List.mem_cons_self ..,hy⟩
    · exact ⟨neg,by simp,(ext y).mpr hy⟩
  obtain ⟨t,first,rest,second,last⟩ := pair_edges read
  let assign : BnodeAssignment i.idom := fun b =>
    if b = "head" then s else if b = "tail" then t else
    if b = "complement" then neg else i.iIri owlThing
  refine ⟨?_,assign,?_⟩
  · have rdf (u : WfIri) (hu : u ∈ Spec2004.rdfNames) := sem.rdf.names u (.inl hu)
    unfold classGoalFor
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨nx.1,nx.2.1,trivial⟩
    · exact ⟨trivial,nc.2⟩
    · exact ⟨trivial,sem.names.1 owlUnionOf (by unfold Names.owl; decide +kernel),trivial⟩
    · exact ⟨trivial,rdf rdfFirst (by decide +kernel),nc.1⟩
    · exact ⟨trivial,rdf rdfRest (by decide +kernel),trivial⟩
    · exact ⟨trivial,rdf rdfFirst (by decide +kernel),trivial⟩
    · exact ⟨trivial,rdf rdfRest (by decide +kernel),rdf rdfNil (by decide +kernel)⟩
    · exact nc
    · exact ⟨trivial,nc.2.1,sem.rdf.schemaNames RDFS.rdfsClass
        (by unfold rdfsVocabulary; decide +kernel)⟩
    · exact ⟨trivial,sem.names.1 owlComplementOf (by unfold Names.owl; decide +kernel),nc.1⟩
  · unfold classGoalFor
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨tx.1,tx.2⟩
    · exact ⟨tc.1,(cls _).mpr thing.1⟩
    · exact ⟨sem.rdf.properties _ _ _ union,union⟩
    · exact ⟨sem.rdf.properties _ _ _ first,first⟩
    · exact ⟨sem.rdf.properties _ _ _ rest,rest⟩
    · exact ⟨sem.rdf.properties _ _ _ second,second⟩
    · exact ⟨sem.rdf.properties _ _ _ last,last⟩
    · exact ⟨tc.1,tc.2⟩
    · exact ⟨tc.1,hn⟩
    · exact ⟨sem.rdf.properties _ _ _ comp,comp⟩

/-- The forward direction of Table 5.8 types the two ranges. After
comprehension supplies the sequence and intersection, every target
belongs to that intersection by Table 5.4. The reverse direction of
Table 5.8 then yields the asserted range. -/
theorem range_graph (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (bools : Booleans i) {q a b : WfIri}
    (sat : Spec2004.Satisfies v l (rangePremiseFor q a b)) :
    Spec2004.Satisfies v l (rangeGoalFor q a b) := by
  obtain ⟨names,_,holds⟩ := sat
  have nq := names _ (.inl rfl)
  have na := names _ (.inr (.inl rfl))
  have nb := names _ (.inr (.inr rfl))
  have tq := holds _ (.inl rfl)
  have range := sem.tables.relations.range (i.iIri q)
  obtain ⟨ip,ha,ra⟩ := (range (i.iIri a)).mp (holds _ (.inr (.inl rfl))).2
  obtain ⟨_,hb,rb⟩ := (range (i.iIri b)).mp (holds _ (.inr (.inr rfl))).2
  obtain ⟨s,read⟩ := seq [i.iIri a,i.iIri b]
  obtain ⟨z,inter⟩ := bools.intersectionOf _ _ read (by simp [ha,hb])
  obtain ⟨hz,_,ext⟩ := (sem.tables.boolean.intersectionOf _ _ _ read).mp inter
  have goal : i.iext (i.iIri rdfsRange) (i.iIri q) z := by
    refine (range z).mpr ⟨ip,hz,fun x y edge => (ext y).mpr ?_⟩
    simp [ra x y edge,rb x y edge]
  obtain ⟨t,first,rest,second,last⟩ := pair_edges read
  let assign : BnodeAssignment i.idom := fun u =>
    if u = "head" then s else if u = "tail" then t else z
  refine ⟨?_,assign,?_⟩
  · have rdf (u : WfIri) (hu : u ∈ Spec2004.rdfNames) := sem.rdf.names u (.inl hu)
    unfold rangeGoalFor
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact nq
    · exact ⟨nq.1,na.2.1,trivial⟩
    · exact ⟨trivial,nq.2.1,sem.names.1 owlClass (by unfold Names.owl; decide +kernel)⟩
    · exact ⟨trivial,sem.names.1 owlIntersectionOf (by unfold Names.owl; decide +kernel),trivial⟩
    · exact ⟨trivial,rdf rdfFirst (by decide +kernel),na.2.2⟩
    · exact ⟨trivial,rdf rdfRest (by decide +kernel),trivial⟩
    · exact ⟨trivial,rdf rdfFirst (by decide +kernel),nb.2.2⟩
    · exact ⟨trivial,rdf rdfRest (by decide +kernel),rdf rdfNil (by decide +kernel)⟩
  · unfold rangeGoalFor
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨tq.1,tq.2⟩
    · exact ⟨sem.rdf.properties _ _ _ goal,goal⟩
    · exact ⟨tq.1,(sem.tables.vocabulary.classes.cls.2 z).mpr hz⟩
    · exact ⟨sem.rdf.properties _ _ _ inter,inter⟩
    · exact ⟨sem.rdf.properties _ _ _ first,first⟩
    · exact ⟨sem.rdf.properties _ _ _ rest,rest⟩
    · exact ⟨sem.rdf.properties _ _ _ second,second⟩
    · exact ⟨sem.rdf.properties _ _ _ last,last⟩

/- In each pair the premise uses rdf:ID. The conclusion uses
premises006#… or premises002#… relative to the conclusion document.
Both spellings resolve to the same premise-document IRIs below. -/
private def individual : WfIri := ⟨"http://www.w3.org/2002/03owlt/Class/premises006#x",rfl⟩
private def clsIRI : WfIri := ⟨"http://www.w3.org/2002/03owlt/Class/premises006#c",rfl⟩
private def propIRI : WfIri := ⟨"http://www.w3.org/2002/03owlt/I5.24/premises002#prop",rfl⟩
private def leftIRI : WfIri := ⟨"http://www.w3.org/2002/03owlt/I5.24/premises002#A",rfl⟩
private def rightIRI : WfIri := ⟨"http://www.w3.org/2002/03owlt/I5.24/premises002#B",rfl⟩

def classPremise : Graph2004 := classPremiseFor individual clsIRI
def classGoal : Graph2004 := classGoalFor individual clsIRI
def rangePremise : Graph2004 := rangePremiseFor propIRI leftIRI rightIRI
def rangeGoal : Graph2004 := rangeGoalFor propIRI leftIRI rightIRI

theorem webOnt_Class_006 (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (bools : Booleans i) (sat : Spec2004.Satisfies v l classPremise) :
    Spec2004.Satisfies v l classGoal :=
  class_graph sem seq bools sat

theorem webOnt_I5_24_002 (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (bools : Booleans i) (sat : Spec2004.Satisfies v l rangePremise) :
    Spec2004.Satisfies v l rangeGoal :=
  range_graph sem seq bools sat

theorem classAbsent : ¬ classPremise.vocabulary.iri rdfFirst := by
  rintro ⟨t,mem,occurs⟩
  unfold classPremise classPremiseFor at mem
  rcases mem with rfl | rfl <;> revert occurs <;> decide +kernel

theorem classNoTyped (t : Typed) : ¬ classPremise.vocabulary.typed t := by
  rintro ⟨s,mem,lit⟩
  unfold classPremise classPremiseFor at mem
  rcases mem with rfl | rfl <;> contradiction

theorem classRequired : ∃ t, classGoal t ∧ t.p = rdfFirst :=
  ⟨⟨.bnode "head",rdfFirst,.iri clsIRI⟩,.inr (.inr (.inr (.inl rfl))),rfl⟩

theorem rangeAbsent : ¬ rangePremise.vocabulary.iri rdfFirst := by
  rintro ⟨t,mem,occurs⟩
  unfold rangePremise rangePremiseFor at mem
  rcases mem with rfl | rfl | rfl <;> revert occurs <;> decide +kernel

theorem rangeNoTyped (t : Typed) : ¬ rangePremise.vocabulary.typed t := by
  rintro ⟨s,mem,lit⟩
  unfold rangePremise rangePremiseFor at mem
  rcases mem with rfl | rfl | rfl <;> contradiction

theorem rangeRequired : ∃ t, rangeGoal t ∧ t.p = rdfFirst :=
  ⟨⟨.bnode "head",rdfFirst,.iri leftIRI⟩,.inr (.inr (.inr (.inr (.inl rfl)))),rfl⟩

#print axioms class_graph
#print axioms range_graph
#print axioms webOnt_Class_006
#print axioms webOnt_I5_24_002
#print axioms classAbsent
#print axioms classNoTyped
#print axioms classRequired
#print axioms rangeAbsent
#print axioms rangeNoTyped
#print axioms rangeRequired
end L4Factoidal.OWL.RdfBased.Comprehension.PairTests
