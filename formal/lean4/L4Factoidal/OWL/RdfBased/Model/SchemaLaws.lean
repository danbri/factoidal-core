/-
RDF Semantics (10 February 2004), §§3.1 and 4.1.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#RDFSINTERP
OWL 2 RDF-Based Semantics (11 December 2012), §5, especially Table 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Derive the RDFS semantic conditions common to interpretations satisfying
the OWL tables. Keep the RDF interpretation, RDFS vocabulary, axiomatic
triples and container membership condition explicit.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF Spec2004 L4Factoidal.RDFS

variable {i : RDF.Interp} {p : Parameters i}

/-- The RDFS axioms type both ends of the required subproperty link.
Table 5.8 then reduces the remaining condition to extension inclusion. -/
theorem member_of_inclusion (ht : SemanticTables i p) (rows : GraphDen.Satisfies i rdfsAxioms)
    (inc : ∀ x, TypeOf i x rdfsContainerMembershipProperty →
      ∀ a b, i.iext x a b → i.iext (i.iIri rdfsMember) a b) :
    ∀ x, TypeOf i x rdfsContainerMembershipProperty →
      i.iext (i.iIri rdfsSubPropertyOf) x (i.iIri rdfsMember) := by
  obtain ⟨_,holds⟩ := rows
  have sub : i.iext (i.iIri rdfsSubClassOf) (i.iIri rdfsContainerMembershipProperty)
      (i.iIri rdfProperty) :=
    holds _ ((mem_rdfsAxioms rdfsContainerMembershipProperty rdfsSubClassOf rdfProperty).mpr
      (.inl (by decide +kernel)))
  have dom : i.iext (i.iIri rdfsDomain) (i.iIri rdfsMember) (i.iIri rdfsResource) :=
    holds _ ((mem_rdfsAxioms rdfsMember rdfsDomain rdfsResource).mpr (.inl (by decide +kernel)))
  intro x hx
  exact (ht.relations.subPropertyOf x _).mpr
    ⟨((ht.relations.subClassOf _ _).mp sub).2.2 x hx,
      ((ht.relations.domain _ _).mp dom).1,inc x hx⟩

/-- One sufficient choice for models is the universal membership relation. -/
theorem member_of_universal (ht : SemanticTables i p) (rows : GraphDen.Satisfies i rdfsAxioms)
    (all : ∀ a b, i.iext (i.iIri rdfsMember) a b) :
    ∀ x, TypeOf i x rdfsContainerMembershipProperty →
      i.iext (i.iIri rdfsSubPropertyOf) x (i.iIri rdfsMember) :=
  member_of_inclusion ht rows (fun _ _ a b _ => all a b)

/-- Extend an RDF interpretation to RDFS using the OWL tables. No
assumptions about the representation or size of the domain are needed. -/
theorem schema_of_tables {v : Vocabulary} {l : Assignment i} {xml : String → Option i.idom}
    (ht : SemanticTables i p) (rdf : Rdf v l (fun x => TypeOf i x rdfsLiteral) xml)
    (names : ∀ u, rdfsVocabulary u → v.iri u) (rows : GraphDen.Satisfies i rdfsAxioms)
    (member : ∀ x, TypeOf i x rdfsContainerMembershipProperty →
      i.iext (i.iIri rdfsSubPropertyOf) x (i.iIri rdfsMember)) : Rdfs v l xml where
  toRdf := rdf
  schemaNames := names
  schemaAxioms := rows
  resource := ht.vocabulary.classes.resource.2
  domain p c x y h := ((ht.relations.domain p c).mp h).2.2 x y
  range p c x y h := ((ht.relations.range p c).mp h).2.2 x y
  subPropRefl p hp := (ht.relations.subPropertyOf p p).mpr ⟨hp,hp,fun _ _ h => h⟩
  subPropTrans p q r pq qr := by
    obtain ⟨hp,_,left⟩ := (ht.relations.subPropertyOf p q).mp pq
    obtain ⟨_,hr,right⟩ := (ht.relations.subPropertyOf q r).mp qr
    exact (ht.relations.subPropertyOf p r).mpr ⟨hp,hr,fun x y h => right x y (left x y h)⟩
  subProp p q := (ht.relations.subPropertyOf p q).mp
  classResource c hc := (ht.relations.subClassOf c _).mpr
    ⟨hc,ht.vocabulary.classes.resource.1,fun x _ => ht.vocabulary.classes.resource.2 x⟩
  subClassRefl c hc := (ht.relations.subClassOf c c).mpr ⟨hc,hc,fun _ h => h⟩
  subClassTrans a b c ab bc := by
    obtain ⟨ha,_,left⟩ := (ht.relations.subClassOf a b).mp ab
    obtain ⟨_,hc,right⟩ := (ht.relations.subClassOf b c).mp bc
    exact (ht.relations.subClassOf a c).mpr ⟨ha,hc,fun x h => right x (left x h)⟩
  subClass c d := (ht.relations.subClassOf c d).mp
  member := member
  literal c hc := (ht.relations.subClassOf c _).mpr
    ⟨(ht.vocabulary.parts.datatype _ hc).1,
      (ht.vocabulary.parts.datatype _ ht.vocabulary.classes.literal).1,
      (ht.vocabulary.parts.datatype _ hc).2⟩

#print axioms member_of_inclusion
#print axioms member_of_universal
#print axioms schema_of_tables
end L4Factoidal.OWL.RdfBased.Model
