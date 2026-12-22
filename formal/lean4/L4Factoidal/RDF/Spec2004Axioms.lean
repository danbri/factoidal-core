/-
RDF Semantics, 10 February 2004, §§3.1 and 4.1.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#RDFINTERP
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#RDFSINTERP

Each table defines a set of triples. The fixed rows can be enumerated.
The rows for rdf:_1, rdf:_2, ... quantify over every positive decimal
suffix without leading zeros, independently of any input graph.
-/
import L4Factoidal.RDF.Interpretation
import L4Factoidal.RDF.ContainerMembership

namespace L4Factoidal.RDF.Spec2004
open L4Factoidal.RDFS

/-! ## Vocabulary -/

def rdfNames : List WfIri :=
  [rdfType, rdfProperty, rdfXMLLiteral, rdfNil, rdfList, rdfStatement,
   rdfSubject, rdfPredicate, rdfObject, rdfFirst, rdfRest, rdfSeq, rdfBag,
   rdfAlt, rdfValue]

/-- §3.1, rdfV. -/
def rdfVocabulary (i : WfIri) : Prop := i ∈ rdfNames ∨ IsRdfMemberIri i

def rdfsNames : List WfIri :=
  [rdfsDomain, rdfsRange, rdfsResource, rdfsLiteral, rdfsDatatype, rdfsClass,
   rdfsSubClassOf, rdfsSubPropertyOf, rdfsMember, rdfsContainer,
   rdfsContainerMembershipProperty, rdfsComment, rdfsSeeAlso, rdfsIsDefinedBy,
   rdfsLabel]

/-- §4.1, rdfsV. An RDFS interpretation uses the union of V, rdfV and rdfsV. -/
def rdfsVocabulary (i : WfIri) : Prop := i ∈ rdfsNames

/-! ## Axiomatic triples -/

def rdfRows : List (WfIri × WfIri × WfIri) :=
  [(rdfType, rdfType, rdfProperty),
   (rdfSubject, rdfType, rdfProperty),
   (rdfPredicate, rdfType, rdfProperty),
   (rdfObject, rdfType, rdfProperty),
   (rdfFirst, rdfType, rdfProperty),
   (rdfRest, rdfType, rdfProperty),
   (rdfValue, rdfType, rdfProperty),
   (rdfNil, rdfType, rdfList)]

def rdfsRows : List (WfIri × WfIri × WfIri) :=
  [(rdfType, rdfsDomain, rdfsResource),
   (rdfsDomain, rdfsDomain, rdfProperty),
   (rdfsRange, rdfsDomain, rdfProperty),
   (rdfsSubPropertyOf, rdfsDomain, rdfProperty),
   (rdfsSubClassOf, rdfsDomain, rdfsClass),
   (rdfSubject, rdfsDomain, rdfStatement),
   (rdfPredicate, rdfsDomain, rdfStatement),
   (rdfObject, rdfsDomain, rdfStatement),
   (rdfsMember, rdfsDomain, rdfsResource),
   (rdfFirst, rdfsDomain, rdfList),
   (rdfRest, rdfsDomain, rdfList),
   (rdfsSeeAlso, rdfsDomain, rdfsResource),
   (rdfsIsDefinedBy, rdfsDomain, rdfsResource),
   (rdfsComment, rdfsDomain, rdfsResource),
   (rdfsLabel, rdfsDomain, rdfsResource),
   (rdfValue, rdfsDomain, rdfsResource),
   (rdfType, rdfsRange, rdfsClass),
   (rdfsDomain, rdfsRange, rdfsClass),
   (rdfsRange, rdfsRange, rdfsClass),
   (rdfsSubPropertyOf, rdfsRange, rdfProperty),
   (rdfsSubClassOf, rdfsRange, rdfsClass),
   (rdfSubject, rdfsRange, rdfsResource),
   (rdfPredicate, rdfsRange, rdfsResource),
   (rdfObject, rdfsRange, rdfsResource),
   (rdfsMember, rdfsRange, rdfsResource),
   (rdfFirst, rdfsRange, rdfsResource),
   (rdfRest, rdfsRange, rdfList),
   (rdfsSeeAlso, rdfsRange, rdfsResource),
   (rdfsIsDefinedBy, rdfsRange, rdfsResource),
   (rdfsComment, rdfsRange, rdfsLiteral),
   (rdfsLabel, rdfsRange, rdfsLiteral),
   (rdfValue, rdfsRange, rdfsResource),
   (rdfAlt, rdfsSubClassOf, rdfsContainer),
   (rdfBag, rdfsSubClassOf, rdfsContainer),
   (rdfSeq, rdfsSubClassOf, rdfsContainer),
   (rdfsContainerMembershipProperty, rdfsSubClassOf, rdfProperty),
   (rdfsIsDefinedBy, rdfsSubPropertyOf, rdfsSeeAlso),
   (rdfXMLLiteral, rdfType, rdfsDatatype),
   (rdfXMLLiteral, rdfsSubClassOf, rdfsLiteral),
   (rdfsDatatype, rdfsSubClassOf, rdfsClass)]

private def table (rows : List (WfIri × WfIri × WfIri))
    (perMember : List (WfIri × WfIri)) : GraphDen :=
  ⟨fun
    | ⟨.iri s,p,.iri o⟩ => (s,p,o) ∈ rows ∨ IsRdfMemberIri s ∧ (p,o) ∈ perMember
    | _ => False⟩

/-- §3.1, RDF axiomatic triples. -/
def rdfAxioms : GraphDen := table rdfRows [(rdfType, rdfProperty)]

/-- §4.1, RDFS axiomatic triples. These are additional to the §3.1
requirements inherited by every RDFS interpretation. -/
def rdfsAxioms : GraphDen := table rdfsRows
  [(rdfType, rdfsContainerMembershipProperty),
   (rdfsDomain, rdfsResource),
   (rdfsRange, rdfsResource)]

theorem mem_rdfAxioms (s p o : WfIri) :
    ⟨.iri s,p,.iri o⟩ ∈ rdfAxioms ↔
      (s,p,o) ∈ rdfRows ∨ IsRdfMemberIri s ∧ p = rdfType ∧ o = rdfProperty := by
  change _ ∨ _ ∧ (p,o) ∈ [(rdfType,rdfProperty)] ↔ _
  simp only [List.mem_singleton, Prod.mk.injEq]

theorem mem_rdfsAxioms (s p o : WfIri) :
    ⟨.iri s,p,.iri o⟩ ∈ rdfsAxioms ↔ (s,p,o) ∈ rdfsRows ∨ IsRdfMemberIri s ∧
      ((p = rdfType ∧ o = rdfsContainerMembershipProperty) ∨
       (p = rdfsDomain ∧ o = rdfsResource) ∨ (p = rdfsRange ∧ o = rdfsResource)) := by
  change _ ∨ _ ∧ (p,o) ∈ [(rdfType,rdfsContainerMembershipProperty),
    (rdfsDomain,rdfsResource),(rdfsRange,rdfsResource)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

/-! ## Vocabulary and groundness -/

/-- All three positions contain URI references from the given vocabulary. -/
def IriTripleOver (v : WfIri → Prop) (t : Triple) : Prop :=
  ∃ s p o, t = ⟨.iri s,p,.iri o⟩ ∧ v s ∧ v p ∧ v o

private theorem table_over {names : List WfIri} {v : WfIri → Prop}
    {rows : List (WfIri × WfIri × WfIri)} {family : List (WfIri × WfIri)}
    (fixed : ∀ r ∈ rows, r.1 ∈ names ∧ r.2.1 ∈ names ∧ r.2.2 ∈ names)
    (schema : ∀ r ∈ family, r.1 ∈ names ∧ r.2 ∈ names)
    (named : ∀ i ∈ names, v i) (member : ∀ i, IsRdfMemberIri i → v i)
    {t : Triple} (h : t ∈ table rows family) : IriTripleOver v t := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> try exact False.elim h
  rename_i s o
  refine ⟨s,p,o,rfl,?_⟩
  rcases h with row | ⟨index,pair⟩
  · obtain ⟨hs,hp,ho⟩ := fixed (s,p,o) row
    exact ⟨named _ hs,named _ hp,named _ ho⟩
  · obtain ⟨hp,ho⟩ := schema (p,o) pair
    exact ⟨member _ index,named _ hp,named _ ho⟩

theorem rdfAxioms_over {t : Triple} (h : t ∈ rdfAxioms) : IriTripleOver rdfVocabulary t := by
  refine table_over (names := rdfNames) ?_ ?_ (fun _ hi => .inl hi) (fun _ hi => .inr hi) h
  all_goals decide +kernel

theorem rdfsAxioms_over {t : Triple} (h : t ∈ rdfsAxioms) :
    IriTripleOver (fun i => rdfVocabulary i ∨ rdfsVocabulary i) t := by
  refine table_over (names := rdfNames ++ rdfsNames) ?_ ?_ ?_ (fun _ hi => .inl (.inr hi)) h
  · decide +kernel
  · decide +kernel
  · exact fun _ hi => (List.mem_append.mp hi).imp_left Or.inl

/-- Any blank-node assignment works on such a graph once one does. -/
theorem satisfies_iri_iff {g : GraphDen} {v : WfIri → Prop}
    (over : ∀ ⦃t⦄, t ∈ g → IriTripleOver v t) (i : Interp) (a : BnodeAssignment i.idom) :
    GraphDen.Satisfies i g ↔ GraphDen.HoldsAll i a g := by
  refine ⟨?_, fun sat => ⟨a,sat⟩⟩
  rintro ⟨b,sat⟩ t ht
  obtain ⟨s,p,o,rfl,_⟩ := over ht
  exact sat _ ht

#print axioms rdfAxioms_over
#print axioms rdfsAxioms_over
#print axioms satisfies_iri_iff

end L4Factoidal.RDF.Spec2004
