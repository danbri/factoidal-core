/-
OWL 2 RDF-Based Semantics, Tables 5.6 and 5.8. The numbered controls
refer to WebOnt-I5.8 in the W3C catalogue. The graph proof for 004
uses RDF 2004 §5.1 with the literal coverage correction.
-/
import L4Factoidal.OWL.RdfBased.ByteRangeCheck

namespace L4Factoidal.OWL.RdfBased.ByteRangeCheck.Tests
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)

private def q : WfIri := ⟨"urn:q",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def header : Triple := ⟨.bnode "o",rdfType,.iri owlOntology⟩
private def member : Triple := ⟨.iri x,rdfType,.bnode "z"⟩
private def onP : Triple := ⟨.bnode "z",owlOnProperty,.iri q⟩
private def amount (n : String) (b := owlCardinality) : Triple :=
  ⟨.bnode "z",b,.literal ⟨⟨n,xsdNonNegativeInteger,none,none⟩,rfl⟩⟩
private def rangeOf (d : WfIri) : Triple := ⟨.iri q,rdfsRange,.iri d⟩
private def source (n : String) : List Triple :=
  [header,member,⟨.bnode "z",rdfType,.iri owlRestriction⟩,onP,
   ⟨.iri q,rdfType,.iri owlDatatypeProperty⟩,rangeOf xsdByte,amount n]

-- 001 and 003 exceed the limits. At and below the limits the
-- checker gives no answer on consistency.
#guard clash (source "257")
#guard !clash (source "256")
#guard clash (rangeOf xsdUnsignedInt :: source "129")
#guard !clash (rangeOf xsdUnsignedInt :: source "128")
#guard !clash (rangeOf xsdUnsignedInt :: source "127")
#guard clash ((source "257").reverse ++ source "257")
#guard !clash (source "256" ++ (source "256").reverse)

-- Noncanonical forms, a minimum and two one-sided ranges.
#guard clash [member,onP,amount "+0257" owlMinCardinality,rangeOf xsdByte]
#guard clash [member,onP,amount "2",rangeOf xsdNonNegativeInteger,rangeOf xsdNonPositiveInteger]
#guard !clash [member,onP,amount "1",rangeOf xsdNonNegativeInteger,rangeOf xsdNonPositiveInteger]
#guard clash [member,onP,amount "1",rangeOf xsdNegativeInteger,rangeOf xsdPositiveInteger]
#guard !clash [member,onP,amount "0",rangeOf xsdNegativeInteger,rangeOf xsdPositiveInteger]
#guard clash [member,onP,amount "65537",rangeOf xsdUnsignedShort]
#guard !clash [member,onP,amount "65536",rangeOf xsdUnsignedShort]
#guard !clash [member,onP,amount "65537",rangeOf xsdInteger]
#guard !clash [member,onP,amount "65537",rangeOf xsdString]

-- Each link is necessary. A contradictory class can have no members.
#guard !clash [onP,amount "257",rangeOf xsdByte]
#guard !clash [member,{onP with s := .bnode "other"},amount "257",rangeOf xsdByte]
#guard !clash [member,onP,amount "257" owlMaxCardinality,rangeOf xsdByte]
#guard !clash [member,onP,amount "-257",rangeOf xsdByte]
#guard !clash [member,onP,amount "129",rangeOf xsdByte,{rangeOf xsdUnsignedInt with s := .iri x}]
#guard clash (⟨.iri x,q,.literal (Literal.string "extra")⟩ :: source "257")
#guard !clash (⟨.iri x,q,.tripleTerm (.iri x) q (.iri q)⟩ :: source "257")

theorem reorder (xs : List Triple) : clash (xs.reverse ++ xs) = clash xs :=
  clash_congr (by simp)

/-! ## The complete 004 graph pair -/

private def h : Statement := ⟨.bnode "ontology",rdfType,.iri owlOntology⟩
private def prop (u : WfIri) : Statement := ⟨.iri u,rdfType,.iri owlDatatypeProperty⟩
private def use (a : WfIri) : Statement := ⟨.iri a,rdfType,.bnode "restriction"⟩
private def count : Statement :=
  ⟨.bnode "restriction",owlCardinality,.typed ⟨"128",xsdNonNegativeInteger⟩⟩
private def onProperty (u : WfIri) : Statement := ⟨.bnode "restriction",owlOnProperty,.iri u⟩
private def bound (u d : WfIri) : Statement := ⟨.iri u,rdfsRange,.iri d⟩

def premise (a u : WfIri) : Graph2004 := fun t =>
  t ∈ [h,prop u,use a,count,onProperty u,bound u xsdByte,bound u xsdUnsignedInt,
    ⟨.bnode "restriction",rdfType,.iri owlRestriction⟩]

def goal (a u : WfIri) : Graph2004 := fun t =>
  t ∈ [h,prop u,⟨.iri a,rdfType,.iri owlThing⟩,⟨.iri a,u,.typed ⟨"5",xsdByte⟩⟩]

/-- The two asserted ranges limit the values to 0 through 127.
Requiring 128 distinct values therefore forces 5. This proves the
implication, independently of a consistency witness for the premise. -/
theorem saturated (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (multiple : Bool) (a u : WfIri) :
    Rdf2004.Entails (JointDatatypes.rdf o iri tag .corrected) multiple
      (· = premise a u) (· = goal a u) := by
  rintro v i l p embed sem sat _ rfl
  obtain ⟨cover,α,sourceSat⟩ := sat _ rfl
  have hdr : premise a u h := by simp [premise]
  have dp : premise a u (prop u) := by simp [premise]
  have mem : premise a u (use a) := by simp [premise]
  have size : premise a u count := by simp [premise]
  have n : l.typed ⟨"128",xsdNonNegativeInteger⟩ = p.numbers.value 128 :=
    MaximumNumerals.sound sem (cover _ size).2.2 (by decide +kernel)
  have value := (sourceSat _ size).2
  change i.iext (i.iIri owlCardinality) (α "restriction")
    (l.typed ⟨"128",xsdNonNegativeInteger⟩) at value
  rw [n] at value
  have forced := ByteRange.saturated_unsignedInt sem
    (x := i.iIri a) (z := α "restriction") (q := i.iIri u) (k := 5)
    (sourceSat _ mem).2 (sourceSat (onProperty u) (by simp [premise])).2 value
    (sourceSat (bound u xsdByte) (by simp [premise])).2
    (sourceSat (bound u xsdUnsignedInt) (by simp [premise])).2 rfl (by decide)
  have ok : MaximumNumerals.check ⟨"5",xsdByte⟩ 5 = true := by decide +kernel
  obtain ⟨entry,lex⟩ := MaximumNumerals.numeral (JointDatatypes.source o iri tag) ok
  have typed : v.typed ⟨"5",xsdByte⟩ := sem.coverage rfl _ _ entry _ _ lex
  have target := MaximumNumerals.sound sem typed ok
  have each (t : Statement) (ht : goal a u t) : v.CoversStatement t ∧ Holds l α t := by
    simp only [goal,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨cover h hdr,sourceSat h hdr⟩
    · exact ⟨cover _ dp,sourceSat _ dp⟩
    · exact ⟨⟨(cover _ mem).1,(cover _ mem).2.1,sem.names.1 owlThing
        (by unfold Names.owl; decide +kernel)⟩,
        (sourceSat _ mem).1,sem.tables.vocabulary.classes.thing.2 _⟩
    · refine ⟨⟨(cover _ mem).1,(cover _ dp).1,typed⟩,
        (sem.tables.vocabulary.parts.dataProperty _ (sourceSat _ dp).2).1,?_⟩
      change i.iext (i.iIri u) (i.iIri a) (l.typed ⟨"5",xsdByte⟩)
      rwa [target]
  exact ⟨fun t ht => (each t ht).1,α,fun t ht => (each t ht).2⟩

#print axioms reorder
#print axioms saturated
end L4Factoidal.OWL.RdfBased.ByteRangeCheck.Tests
