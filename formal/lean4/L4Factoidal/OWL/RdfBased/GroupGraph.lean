/-
RDF Semantics (2004), §1.5, and OWL 2 RDF-Based Semantics (2012), Table 5.10.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An ontology declaration and a group with three named members. The
same shape can introduce a disjoint group or a set of different
individuals. A single assignment must realise all the list edges.
-/
import L4Factoidal.OWL.RdfBased.PropertyGroupWitness

namespace L4Factoidal.OWL.RdfBased.GroupGraph
open L4Factoidal.RDF RL PropertyGroupWitness
open VocabularyTables (owlOntology)

/-- Five syntactically separate blank nodes. Their assigned resources
may coincide with each other or with the denotations of IRIs. -/
structure Labels where
  ontology : BNodeId
  group : BNodeId
  head : BNodeId
  middle : BNodeId
  last : BNodeId
  distinct : [ontology,group,head,middle,last].Nodup

def graph (n : Labels) (kind a b c : WfIri) : GraphDen :=
  {⟨.bnode n.ontology,rdfType,.iri owlOntology⟩} ∪
  {⟨.bnode n.group,rdfType,.iri kind⟩} ∪
  {⟨.bnode n.group,owlMembers,.bnode n.head⟩} ∪
  {⟨.bnode n.head,rdfFirst,.iri a⟩} ∪
  {⟨.bnode n.head,rdfRest,.bnode n.middle⟩} ∪
  {⟨.bnode n.middle,rdfFirst,.iri b⟩} ∪
  {⟨.bnode n.middle,rdfRest,.bnode n.last⟩} ∪
  {⟨.bnode n.last,rdfFirst,.iri c⟩} ∪
  {⟨.bnode n.last,rdfRest,.iri rdfNil⟩}

variable {i : RDF.Interp} (n : Labels) (kind a b c : WfIri)

/-- Graph satisfaction alone gives this equivalence. The sequence
head in the members assertion is the subject of the first list cell. -/
theorem satisfies_iff :
    GraphDen.Satisfies i (graph n kind a b c) ↔
      (∃ o, icext i o (i.iIri owlOntology)) ∧
      Members i kind [i.iIri a,i.iIri b,i.iIri c] := by
  simp only [GraphDen.Satisfies,GraphDen.HoldsAll,graph,GraphDen.mem_union,
    GraphDen.mem_singleton,or_imp,forall_and,forall_eq,and_assoc]
  constructor
  · rintro ⟨f,header,typed,link,first,rest,second,next,third,last⟩
    exact ⟨⟨f n.ontology,header⟩,f n.group,f n.head,typed,link,
      f n.middle,first,rest,f n.last,second,next,i.iIri rdfNil,third,last,rfl⟩
  · rintro ⟨⟨o,header⟩,z,s,typed,link,read⟩
    simp only [SeqIs] at read
    obtain ⟨u,first,rest,v,second,next,_,third,last,rfl⟩ := read
    have ne := n.distinct
    simp [List.nodup_cons] at ne
    obtain ⟨⟨og,oh,om,ol⟩,⟨gh,gm,gl⟩,⟨hm,hl⟩,ml⟩ := ne
    refine ⟨fun k => if n.ontology = k then o else if n.group = k then z else
      if n.head = k then s else if n.middle = k then u else v,?_⟩
    simp only [TripleHolds,denotSubject,denotTerm,og,oh,om,ol,gh,gm,gl,hm,hl,ml,↓reduceIte]
    exact ⟨header,typed,link,first,rest,second,next,third,last⟩


/-- Extract the group from a larger graph without making independent
choices for occurrences of the same blank node. -/
theorem of_union {g : GraphDen} (sat : GraphDen.Satisfies i (graph n kind a b c ∪ g)) :
    (∃ o, icext i o (i.iIri owlOntology)) ∧
    Members i kind [i.iIri a,i.iIri b,i.iIri c] ∧ GraphDen.Satisfies i g := by
  obtain ⟨f,holds⟩ := sat
  obtain ⟨header,group⟩ := (satisfies_iff n kind a b c).mp
    ⟨f,fun t ht => holds t (.inl ht)⟩
  exact ⟨header,group,f,fun t ht => holds t (.inr ht)⟩

#print axioms satisfies_iff
#print axioms of_union
end L4Factoidal.OWL.RdfBased.GroupGraph
