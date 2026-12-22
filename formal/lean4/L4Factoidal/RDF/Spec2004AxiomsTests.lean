/-
Controls for the 2004 RDF and RDFS vocabularies and axiomatic triples.
-/
import L4Factoidal.RDF.Spec2004Axioms

namespace L4Factoidal.RDF.Spec2004.Tests
open L4Factoidal.RDFS

#guard rdfNames.length == 15 && rdfNames.eraseDups.length == 15
#guard rdfsNames.length == 15 && rdfsNames.eraseDups.length == 15
#guard rdfRows.length == 8 && rdfRows.eraseDups.length == 8
#guard rdfsRows.length == 40 && rdfsRows.eraseDups.length == 40
#guard rdfsRows.countP (fun r => r.2.1 == rdfsDomain) == 16
#guard rdfsRows.countP (fun r => r.2.1 == rdfsRange) == 16

-- The recogniser is confined to controls. The graph definitions
-- quantify over all positive decimal suffixes directly.
local instance (i : WfIri) : Decidable (IsRdfMemberIri i) :=
  decidable_of_iff _ (memberDigits_isSome_iff i)

local instance (i : WfIri) : Decidable (rdfVocabulary i) := by
  unfold rdfVocabulary
  infer_instance

local instance (i : WfIri) : Decidable (rdfsVocabulary i) := by
  unfold rdfsVocabulary
  infer_instance

local instance (s p o : WfIri) :
    Decidable (Triple.mk (.iri s) p (.iri o) ∈ rdfAxioms) :=
  decidable_of_iff _ (mem_rdfAxioms s p o).symm

local instance (s p o : WfIri) :
    Decidable (Triple.mk (.iri s) p (.iri o) ∈ rdfsAxioms) :=
  decidable_of_iff _ (mem_rdfsAxioms s p o).symm

private def zero : WfIri := ⟨rdfMemberIriStr "0",rfl⟩
private def padded : WfIri := ⟨rdfMemberIriStr "01",rfl⟩
private def large : WfIri := ⟨rdfMemberIriStr "999999999999999999999999999999",rfl⟩

#guard rdfVocabulary rdfXMLLiteral
#guard !decide (rdfsVocabulary rdfXMLLiteral)
#guard rdfsVocabulary rdfsDatatype
#guard !decide (rdfVocabulary rdfsDatatype)
#guard rdfVocabulary rdf1
#guard rdfVocabulary large
#guard !decide (rdfVocabulary zero)
#guard !decide (rdfVocabulary padded)
#guard !decide (rdfVocabulary rdfReifies)
#guard !decide (rdfsVocabulary rdfsProposition)

#guard Triple.mk (.iri rdfNil) rdfType (.iri rdfList) ∈ rdfAxioms
#guard Triple.mk (.iri rdfValue) rdfType (.iri rdfProperty) ∈ rdfAxioms
#guard Triple.mk (.iri rdfNil) rdfType (.iri rdfList) ∉ rdfsAxioms
#guard Triple.mk (.iri rdfXMLLiteral) rdfType (.iri rdfsDatatype) ∈ rdfsAxioms
#guard Triple.mk (.iri rdfXMLLiteral) rdfsSubClassOf (.iri rdfsLiteral) ∈ rdfsAxioms
#guard Triple.mk (.iri rdfXMLLiteral) rdfType (.iri rdfsDatatype) ∉ rdfAxioms
#guard Triple.mk (.iri rdfPredicate) rdfsRange (.iri rdfsResource) ∈ rdfsAxioms
#guard Triple.mk (.iri rdfPredicate) rdfsRange (.iri rdfProperty) ∉ rdfsAxioms
#guard Triple.mk (.iri rdfFirst) rdfsRange (.iri rdfsResource) ∈ rdfsAxioms
#guard Triple.mk (.iri rdfRest) rdfsRange (.iri rdfList) ∈ rdfsAxioms
#guard Triple.mk (.iri rdfsIsDefinedBy) rdfsSubPropertyOf (.iri rdfsSeeAlso) ∈ rdfsAxioms
#guard Triple.mk (.iri rdfsSeeAlso) rdfsSubPropertyOf (.iri rdfsIsDefinedBy) ∉ rdfsAxioms
#guard Triple.mk (.iri large) rdfType (.iri rdfProperty) ∈ rdfAxioms
#guard Triple.mk (.iri padded) rdfsDomain (.iri rdfsResource) ∉ rdfsAxioms
#guard Triple.mk (.iri zero) rdfType (.iri rdfProperty) ∉ rdfAxioms
#guard Triple.mk (.iri rdfReifies) rdfType (.iri rdfProperty) ∉ rdfAxioms

-- Consequences listed as rdfs-valid or obtained by rdfs12 are
-- distinguished from the axiomatic rows themselves.
#guard Triple.mk (.iri rdfsClass) rdfType (.iri rdfsClass) ∉ rdfsAxioms
#guard Triple.mk (.iri rdf1) rdfsSubPropertyOf (.iri rdfsMember) ∉ rdfsAxioms

example (s : WfIri) (h : IsRdfMemberIri s) :
    rdfVocabulary s ∧
    Triple.mk (.iri s) rdfType (.iri rdfProperty) ∈ rdfAxioms ∧
    Triple.mk (.iri s) rdfType (.iri rdfsContainerMembershipProperty) ∈ rdfsAxioms ∧
    Triple.mk (.iri s) rdfsDomain (.iri rdfsResource) ∈ rdfsAxioms ∧
    Triple.mk (.iri s) rdfsRange (.iri rdfsResource) ∈ rdfsAxioms :=
  ⟨.inr h,
   (mem_rdfAxioms ..).mpr (.inr ⟨h,rfl,rfl⟩),
   (mem_rdfsAxioms ..).mpr (.inr ⟨h,.inl ⟨rfl,rfl⟩⟩),
   (mem_rdfsAxioms ..).mpr (.inr ⟨h,.inr (.inl ⟨rfl,rfl⟩)⟩),
   (mem_rdfsAxioms ..).mpr (.inr ⟨h,.inr (.inr ⟨rfl,rfl⟩)⟩)⟩

example (b : BNodeId) (p : WfIri) (o : Term) :
    Triple.mk (.bnode b) p o ∉ rdfAxioms := fun h => by
  obtain ⟨_,_,_,eq,_⟩ := rdfAxioms_over h
  cases eq

example (s : Subject) (p : WfIri) (l : WfLiteral) :
    Triple.mk s p (.literal l) ∉ rdfsAxioms := fun h => by
  obtain ⟨_,_,_,eq,_⟩ := rdfsAxioms_over h
  cases eq

example (i : Interp) (a : BnodeAssignment i.idom) :
    GraphDen.Satisfies i (rdfAxioms ∪ rdfsAxioms) ↔
      GraphDen.HoldsAll i a rdfAxioms ∧ GraphDen.HoldsAll i a rdfsAxioms := by
  constructor
  · rintro ⟨b,holds⟩
    exact ⟨(satisfies_iri_iff @rdfAxioms_over i a).mp ⟨b,fun t h => holds t (.inl h)⟩,
      (satisfies_iri_iff @rdfsAxioms_over i a).mp ⟨b,fun t h => holds t (.inr h)⟩⟩
  · exact fun ⟨r,s⟩ => ⟨a,fun t h => Or.elim h (r t) (s t)⟩

end L4Factoidal.RDF.Spec2004.Tests
