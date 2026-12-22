/-
OWL 2 RDF-Based Semantics, Tables 5.4 and 5.9, and informative
Tables 8.1 and 8.2. The graphs transcribe the RDF/XML pairs for
WebOnt-equivalentClass-006 and -007 in third_party/testing/owl/all.rdf.
-/
import L4Factoidal.OWL.RdfBased.Comprehension
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Comprehension.DeMorganTests
open L4Factoidal.RDF Spec2004 RL

def premiseFor (u w : WfIri) : Graph2004 := fun t =>
  t = ⟨.iri u,rdfType,.iri RDFS.rdfsClass⟩ ∨
  t = ⟨.iri w,rdfType,.iri RDFS.rdfsClass⟩

/-- The two rdf:parseType="Collection" values each give two list
cells. The rdf:Description elements add no type triples. -/
def conclusionFor (u w : WfIri) : Graph2004 := fun t =>
  t = ⟨.bnode "u1",rdfFirst,.iri u⟩ ∨
  t = ⟨.bnode "u1",rdfRest,.bnode "u2"⟩ ∨
  t = ⟨.bnode "u2",rdfFirst,.iri w⟩ ∨
  t = ⟨.bnode "u2",rdfRest,.iri rdfNil⟩ ∨
  t = ⟨.bnode "union",owlUnionOf,.bnode "u1"⟩ ∨
  t = ⟨.bnode "outside",owlComplementOf,.bnode "union"⟩ ∨
  t = ⟨.bnode "notA",owlComplementOf,.iri u⟩ ∨
  t = ⟨.bnode "notB",owlComplementOf,.iri w⟩ ∨
  t = ⟨.bnode "i1",rdfFirst,.bnode "notA"⟩ ∨
  t = ⟨.bnode "i1",rdfRest,.bnode "i2"⟩ ∨
  t = ⟨.bnode "i2",rdfFirst,.bnode "notB"⟩ ∨
  t = ⟨.bnode "i2",rdfRest,.iri rdfNil⟩ ∨
  t = ⟨.bnode "both",owlIntersectionOf,.bnode "i1"⟩ ∨
  t = ⟨.bnode "both",owlEquivalentClass,.bnode "outside"⟩

-- The premise uses rdf:ID="A" and rdf:ID="B". The conclusion uses
-- premises007#A and premises007#B relative to the conclusions007 base.
def classA : WfIri := ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises007#A",rfl⟩
def classB : WfIri := ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises007#B",rfl⟩
def premise : Graph2004 := premiseFor classA classB
def conclusion : Graph2004 := conclusionFor classA classB

theorem absent : ¬ premise.vocabulary.iri rdfFirst := by
  rintro ⟨t,mem,hit⟩
  unfold premise premiseFor at mem
  rcases mem with rfl | rfl
  all_goals revert hit; decide +kernel

theorem no_typed (t : Typed) : ¬ premise.vocabulary.typed t := by
  rintro ⟨s,mem,hit⟩
  unfold premise premiseFor at mem
  rcases mem with rfl | rfl <;> cases hit

theorem required : ∃ t, conclusion t ∧ t.p = rdfFirst :=
  ⟨⟨.bnode "u1",rdfFirst,.iri classA⟩,.inl rfl,rfl⟩

/-- The 006 pair also describes an anonymous ontology in each graph.
The two blank nodes have separate scopes. -/
def premise006For (u w : WfIri) : Graph2004 := fun t =>
  t = ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩ ∨
  t = ⟨.iri u,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri w,rdfType,.iri owlClass⟩

/-- Explicit typing of the five class expressions in the 006 goal. -/
def classExpressions : Graph2004 := fun t =>
  t = ⟨.bnode "notA",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "notB",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "union",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "outside",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "both",rdfType,.iri owlClass⟩

def conclusion006For (u w : WfIri) : Graph2004 :=
  (conclusionFor u w).union (classExpressions.union (premise006For u w))

def classA006 : WfIri := ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises006#A",rfl⟩
def classB006 : WfIri := ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises006#B",rfl⟩
def premise006 : Graph2004 := premise006For classA006 classB006
def conclusion006 : Graph2004 := conclusion006For classA006 classB006

theorem absent006 : ¬ premise006.vocabulary.iri rdfFirst := by
  rintro ⟨t,mem,hit⟩
  unfold premise006 premise006For at mem
  rcases mem with rfl | rfl | rfl
  all_goals revert hit; decide +kernel

theorem no_typed006 (t : Typed) : ¬ premise006.vocabulary.typed t := by
  rintro ⟨s,mem,hit⟩
  unfold premise006 premise006For at mem
  rcases mem with rfl | rfl | rfl <;> cases hit

theorem required006 : ∃ t, conclusion006 t ∧ t.p = rdfFirst :=
  ⟨⟨.bnode "u1",rdfFirst,.iri classA006⟩,.inl (.inl rfl),rfl⟩

variable {i : RDF.Interp} {p : Parameters i}

/-- Provided the indicated descriptions exist, their equivalence
follows from the ordinary tables without any comprehension premise. -/
theorem de_morgan (h : SemanticTables i p) {a b na nb us iseq u m n : i.idom}
    (ca : i.iext (i.iIri owlComplementOf) na a)
    (cb : i.iext (i.iIri owlComplementOf) nb b)
    (ur : SeqIs i us [a,b]) (union : i.iext (i.iIri owlUnionOf) u us)
    (outside : i.iext (i.iIri owlComplementOf) n u)
    (ir : SeqIs i iseq [na,nb]) (both : i.iext (i.iIri owlIntersectionOf) m iseq) :
    i.iext (i.iIri owlEquivalentClass) m n := by
  have ha := ((h.boolean.complementOf _ _).mp ca).2.2
  have hb := ((h.boolean.complementOf _ _).mp cb).2.2
  have hu := ((h.boolean.unionOf _ _ _ ur).mp union).2.2
  obtain ⟨hn,_,neg⟩ := (h.boolean.complementOf _ _).mp outside
  obtain ⟨hm,_,meet⟩ := (h.boolean.intersectionOf _ _ _ ir).mp both
  apply (h.relations.equivalentClass m n).mpr
  refine ⟨hm,hn,fun x => ?_⟩
  rw [meet,neg,hu]
  simp [ha,hb,not_or]

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
  {v : Vocabulary} {l : Assignment i} {embed : A → i.idom} {u w : WfIri}

private theorem coverage (sem : Rdf2004.Interpretation D multiple v l p embed)
    (hu : v.iri u) (hw : v.iri w) : v.Covers (conclusionFor u w) := by
  have first := sem.rdf.names rdfFirst (.inl (by decide +kernel))
  have rest := sem.rdf.names rdfRest (.inl (by decide +kernel))
  have nil := sem.rdf.names rdfNil (.inl (by decide +kernel))
  have union := sem.names.1 owlUnionOf (by unfold Names.owl; decide +kernel)
  have meet := sem.names.1 owlIntersectionOf (by unfold Names.owl; decide +kernel)
  have neg := sem.names.1 owlComplementOf (by unfold Names.owl; decide +kernel)
  have equiv := sem.names.1 owlEquivalentClass (by unfold Names.owl; decide +kernel)
  intro t mem
  unfold conclusionFor at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨trivial,by assumption,by first | trivial | assumption⟩

/-- Tables 8.1 and 8.2 supply the cells and class expressions.
A single assignment serves the entire conclusion. The ontology
witness is an additional parameter for the 006 graph. -/
private theorem witnesses (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (bools : Booleans i)
    (a : icext i (i.iIri u) (i.iIri RDFS.rdfsClass))
    (b : icext i (i.iIri w) (i.iIri RDFS.rdfsClass)) (header : i.idom) :
    ∃ assign : BnodeAssignment i.idom, assign "ontology" = header ∧
      ∀ t, conclusionFor u w t ∨ classExpressions t → Holds l assign t := by
  obtain ⟨na,ca⟩ := bools.complementOf _ a
  obtain ⟨nb,cb⟩ := bools.complementOf _ b
  have hna := ((sem.tables.boolean.complementOf _ _).mp ca).1
  have hnb := ((sem.tables.boolean.complementOf _ _).mp cb).1
  obtain ⟨u1,ur⟩ := seq [i.iIri u,i.iIri w]
  obtain ⟨join,union⟩ := bools.unionOf _ _ ur (by simp [a,b])
  have hu := ((sem.tables.boolean.unionOf _ _ _ ur).mp union).1
  obtain ⟨neg,outside⟩ := bools.complementOf _ hu
  obtain ⟨i1,ir⟩ := seq [na,nb]
  obtain ⟨meet,both⟩ := bools.intersectionOf _ _ ir (by simp [hna,hnb])
  have hm := ((sem.tables.boolean.intersectionOf _ _ _ ir).mp both).1
  have equiv := de_morgan sem.tables ca cb ur union outside ir both
  obtain ⟨u2,ua,unext,tail⟩ := ur
  obtain ⟨ub,uend⟩ := singleton_edges tail
  obtain ⟨i2,ia,inext,tail⟩ := ir
  obtain ⟨ib,iend⟩ := singleton_edges tail
  let assign : BnodeAssignment i.idom := fun b =>
    if b = "ontology" then header else
    if b = "u1" then u1 else if b = "u2" then u2 else if b = "union" then join else
    if b = "outside" then neg else if b = "notA" then na else if b = "notB" then nb else
    if b = "i1" then i1 else if b = "i2" then i2 else meet
  refine ⟨assign,rfl,?_⟩
  intro t mem
  suffices edge : i.iext (i.iIri t.p) (denotSubject i assign t.s) (l.object assign t.o) from
    ⟨sem.rdf.properties _ _ _ edge,edge⟩
  have cls := sem.tables.vocabulary.classes.cls.2
  unfold conclusionFor classExpressions at mem
  rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl)
  · exact ua
  · exact unext
  · exact ub
  · exact uend
  · exact union
  · exact outside
  · exact ca
  · exact cb
  · exact ia
  · exact inext
  · exact ib
  · exact iend
  · exact both
  · exact equiv
  · exact (cls _).mpr hna
  · exact (cls _).mpr hnb
  · exact (cls _).mpr hu
  · exact (cls _).mpr ((sem.tables.boolean.complementOf _ _).mp outside).1
  · exact (cls _).mpr hm

theorem graph (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (bools : Booleans i) (sat : Spec2004.Satisfies v l (premiseFor u w)) :
    Spec2004.Satisfies v l (conclusionFor u w) := by
  obtain ⟨names,_,holds⟩ := sat
  obtain ⟨a,_,ha⟩ := witnesses (u := u) (w := w) sem seq bools
    (holds _ (.inl rfl)).2 (holds _ (.inr rfl)).2 i.idomWit
  exact ⟨coverage sem (names _ (.inl rfl)).1 (names _ (.inr rfl)).1,a,
    fun t ht => ha t (.inl ht)⟩

theorem graph006 (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (bools : Booleans i) (sat : Spec2004.Satisfies v l (premise006For u w)) :
    Spec2004.Satisfies v l (conclusion006For u w) := by
  obtain ⟨names,old,holds⟩ := sat
  have cls := sem.tables.vocabulary.classes.cls.2
  have ua := names _ (.inr (.inl rfl))
  have wb := names _ (.inr (.inr rfl))
  obtain ⟨a,header,ha⟩ := witnesses (u := u) (w := w) sem seq bools
    ((cls _).mp (holds _ (.inr (.inl rfl))).2)
    ((cls _).mp (holds _ (.inr (.inr rfl))).2) (old "ontology")
  refine ⟨?_,a,?_⟩
  · rintro t (base | extra | decl)
    · exact coverage sem ua.1 wb.1 _ base
    · unfold classExpressions at extra
      rcases extra with rfl | rfl | rfl | rfl | rfl <;> exact ⟨trivial,ua.2⟩
    · exact names _ decl
  · rintro t (base | extra | decl)
    · exact ha _ (.inl base)
    · exact ha _ (.inr extra)
    · unfold premise006For at decl
      rcases decl with rfl | rfl | rfl
      · have h := holds _ (.inl rfl)
        simpa only [Holds,denotSubject,Assignment.object,header] using h
      · exact holds _ (.inr (.inl rfl))
      · exact holds _ (.inr (.inr rfl))

theorem webOnt_equivalentClass_006 (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (bools : Booleans i) (sat : Spec2004.Satisfies v l premise006) :
    Spec2004.Satisfies v l conclusion006 :=
  graph006 sem seq bools sat

theorem webOnt_equivalentClass_007 (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (bools : Booleans i) (sat : Spec2004.Satisfies v l premise) :
    Spec2004.Satisfies v l conclusion :=
  graph sem seq bools sat

#print axioms absent
#print axioms no_typed
#print axioms required
#print axioms absent006
#print axioms no_typed006
#print axioms required006
#print axioms de_morgan
#print axioms graph
#print axioms graph006
#print axioms webOnt_equivalentClass_006
#print axioms webOnt_equivalentClass_007
end L4Factoidal.OWL.RdfBased.Comprehension.DeMorganTests
