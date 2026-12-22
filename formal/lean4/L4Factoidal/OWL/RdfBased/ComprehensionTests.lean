/-
OWL 2 RDF-Based Semantics, Definition 4.2, Table 5.4 and informative
Table 8.1. The positive graph example needs an extra hypothesis about
sequence existence. The model below separates that hypothesis from
the interpretation conditions for both RDF readings and tuple modes.
-/
import L4Factoidal.OWL.RdfBased.Comprehension
import L4Factoidal.OWL.RdfBased.Model.Example

namespace L4Factoidal.OWL.RdfBased.Comprehension.Tests
open L4Factoidal.RDF Spec2004 RL

/-- The two RDF/XML documents of WebOnt-I5.5-005 in
third_party/testing/owl/all.rdf use different bases. The premise
rdf:ID="a" and the conclusion rdf:about="premises005#a" both resolve
to this IRI. The graphs below are transcriptions after resolution. -/
def classIRI : WfIri := ⟨"http://www.w3.org/2002/03owlt/I5.5/premises005#a",rfl⟩

def premise (u : WfIri) : Graph2004 :=
  .singleton ⟨.iri u,rdfType,.iri owlClass⟩

/-- Include the three type triples from the nested typed node
elements. The labels stand for the two anonymous nodes in RDF/XML. -/
def conclusion (u : WfIri) : Graph2004 := fun t =>
  t = ⟨.bnode "union",rdfType,.iri owlClass⟩ ∨
  t = ⟨.bnode "union",owlUnionOf,.bnode "list"⟩ ∨
  t = ⟨.bnode "list",rdfType,.iri RDFS.rdfList⟩ ∨
  t = ⟨.bnode "list",rdfFirst,.iri u⟩ ∨
  t = ⟨.bnode "list",rdfRest,.iri rdfNil⟩ ∨
  t = ⟨.iri u,rdfType,.iri owlClass⟩

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
  {i : RDF.Interp} {v : Vocabulary} {l : Assignment i} {p : Parameters i} {embed : A → i.idom}

/-- One assignment witnesses the entire conclusion. The union node
may denote the named class itself, since Table 5.4 is an equivalence.
Table 8.1 supplies the list node. Tables 8.2 and 8.3 are unused. -/
theorem singleton_graph (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) {u : WfIri} (sat : Spec2004.Satisfies v l (premise u)) :
    Spec2004.Satisfies v l (conclusion u) := by
  obtain ⟨names,a,holds⟩ := sat
  have covered := names _ rfl
  have decl := holds _ rfl
  have cls : icext i (i.iIri u) (i.iIri owlClass) := decl.2
  obtain ⟨s,union,typed,first,rest⟩ := singleton_self sem.tables seq cls
  let assign : BnodeAssignment i.idom := fun b => if b = "list" then s else i.iIri u
  refine ⟨?_,assign,?_⟩
  · have rdf (q : WfIri) (hq : q ∈ Spec2004.rdfNames) := sem.rdf.names q (.inl hq)
    unfold conclusion
    rintro t (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨trivial,covered.2⟩
    · exact ⟨trivial,sem.names.1 _ (by unfold Names.owl; decide +kernel),trivial⟩
    · exact ⟨trivial,covered.2.1,rdf RDFS.rdfList (by decide +kernel)⟩
    · exact ⟨trivial,rdf rdfFirst (by decide +kernel),covered.1⟩
    · exact ⟨trivial,rdf rdfRest (by decide +kernel),rdf rdfNil (by decide +kernel)⟩
    · exact covered
  · unfold conclusion
    rintro t (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨decl.1,cls⟩
    · exact ⟨sem.rdf.properties _ _ _ union,union⟩
    · exact ⟨decl.1,typed⟩
    · exact ⟨sem.rdf.properties _ _ _ first,first⟩
    · exact ⟨sem.rdf.properties _ _ _ rest,rest⟩
    · exact ⟨decl.1,cls⟩

theorem webOnt_I5_5_005 (sem : Rdf2004.Interpretation D multiple v l p embed)
    (seq : Sequences i) (sat : Spec2004.Satisfies v l (premise classIRI)) :
    Spec2004.Satisfies v l (conclusion classIRI) :=
  singleton_graph sem seq sat

open Model

theorem no_sequences : ¬ Sequences model := by
  intro seq
  obtain ⟨s,x,edge⟩ := first_nonempty seq
  exact no_link s x edge

/-- Control with owl:Thing in place of the document-specific name.
The example parameters admit a model of the class declaration with
empty rdf:first. This refutes the general graph implication without
the extra hypothesis for those parameters. -/
theorem without_sequences (r : Reading) (multiple : Bool) :
    ¬ Rdf2004.Entails (Toy.spec Toy.absolute r) multiple
      (· = premise owlThing) (· = conclusion owlThing) := by
  have sem := Toy.interpretation r multiple
  have sat : Spec2004.Satisfies (Toy.effective r) Toy.assignment (premise owlThing) := by
    have decl := (sem.tables.vocabulary.classes.cls.2 _).mpr sem.tables.vocabulary.classes.thing.1
    refine ⟨(Vocabulary.covers_singleton _).mpr ⟨Toy.thing_name,
      sem.rdf.names _ (.inl (List.mem_cons_self ..)),
      sem.names.1 _ (by unfold Names.owl; decide +kernel)⟩,fun _ => model.idomWit,?_⟩
    rintro t (eq : t = ⟨.iri owlThing,rdfType,.iri owlClass⟩)
    subst t
    exact ⟨sem.rdf.properties _ _ _ decl,decl⟩
  intro ent
  obtain ⟨_,a,holds⟩ := ent _ _ _ _ _ sem (by rintro _ rfl; exact sat) _ rfl
  have first := holds ⟨.bnode "list",rdfFirst,.iri owlThing⟩ (.inr (.inr (.inr (.inl rfl))))
  exact no_link _ _ first.2

#print axioms singleton_graph
#print axioms webOnt_I5_5_005
#print axioms no_sequences
#print axioms without_sequences
end L4Factoidal.OWL.RdfBased.Comprehension.Tests
