/-
A graph transformation for OWL 1 data enumerations with typed list cells.

OWL 2 Mapping to RDF Graphs, second edition, §1 and Table 5 use the
node variable y in "x rdf:first y". This separate, opt-in operation
handles literal objects. It leaves the mapping relation unchanged.
RDFS supplies rdf:List as the domain of rdf:first and rdf:rest.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/#rdfs-interpretations

The result below is equality of truth values under the same assignment.
It does not identify the two RDF graphs, their reverse mappings, or the
structural ontologies that might be obtained from them.
-/
import L4Factoidal.RDF.Spec11
import L4Factoidal.RDF.Spec12Regimes

namespace L4Factoidal.OWL.RedundantListTypes
open L4Factoidal.RDF L4Factoidal.RDFS

/-- Require both edges on this very subject. The rdf:rest object can
be a blank node or an IRI. No list terminal or other edge is rewritten. -/
def Redundant (g : GraphDen) (t : Triple) : Prop :=
  t.p = rdfType ∧ t.o = .iri rdfList ∧
  (∃ l, (⟨t.s,rdfFirst,.literal l⟩ : Triple) ∈ g) ∧
  (∃ z : Subject, (⟨t.s,rdfRest,z.toTerm⟩ : Triple) ∈ g)

def clean (g : GraphDen) : GraphDen := ⟨fun t => t ∈ g ∧ ¬ Redundant g t⟩

theorem mem_clean {g : GraphDen} {t : Triple} :
    t ∈ clean g ↔ t ∈ g ∧ ¬ Redundant g t := Iff.rfl

theorem subset (g : GraphDen) : clean g ⊆ g := fun _ ht => (mem_clean.mp ht).1

theorem kept {g : GraphDen} {t : Triple} (other : t.p ≠ rdfType) :
    t ∈ clean g ↔ t ∈ g :=
  ⟨fun h => subset _ h, fun h => mem_clean.mpr ⟨h,fun r => other r.1⟩⟩

private theorem first_ne : rdfFirst ≠ rdfType := by decide
private theorem rest_ne : rdfRest ≠ rdfType := by decide

theorem idempotent (g : GraphDen) : clean (clean g) = clean g := by
  apply GraphDen.ext
  intro t
  refine ⟨fun h => subset _ h, fun h => mem_clean.mpr ⟨h,?_⟩⟩
  rintro ⟨p,o,⟨l,f⟩,⟨z,r⟩⟩
  exact (mem_clean.mp h).2 ⟨p,o,⟨l,subset _ f⟩,⟨z,subset _ r⟩⟩

/-- Only the two retained edges are needed to recover the type assertion.
This formulation permits different truth clauses for literals. -/
theorem preserves (g : GraphDen) (holds : Triple → Prop)
    (recover : ∀ (s : Subject) (l : WfLiteral) (z : Subject),
      holds ⟨s,rdfFirst,.literal l⟩ → holds ⟨s,rdfRest,z.toTerm⟩ →
      holds ⟨s,rdfType,.iri rdfList⟩) :
    (∀ t ∈ clean g, holds t) ↔ ∀ t ∈ g, holds t := by
  refine ⟨?_, fun all t ht => all t (subset g ht)⟩
  intro all t ht
  by_cases r : Redundant g t
  · obtain ⟨s,p,o⟩ := t
    obtain ⟨rfl,rfl,⟨l,f⟩,⟨z,e⟩⟩ := r
    exact recover s l z (all _ ((kept first_ne).mpr f)) (all _ ((kept rest_ne).mpr e))
  · exact all t (mem_clean.mpr ⟨ht,r⟩)

/-- The shared interpretation reduct needs only this consequence of
the domain rule and either of the two RDFS axiomatic triples. -/
def ListDomain (i : Interp) : Prop :=
  (∀ x y, i.iext (i.iIri rdfFirst) x y → icext i x (i.iIri rdfList)) ∨
  (∀ x y, i.iext (i.iIri rdfRest) x y → icext i x (i.iIri rdfList))

theorem holds_iff {i : Interp} (d : ListDomain i) (a : BnodeAssignment i.idom) (g : GraphDen) :
    GraphDen.HoldsAll i a (clean g) ↔ GraphDen.HoldsAll i a g :=
  preserves g (TripleHolds i a) fun _ _ _ f r =>
    d.elim (fun left => left _ _ f) (fun right => right _ _ r)

theorem satisfies_iff {i : Interp} (d : ListDomain i) (g : GraphDen) :
    GraphDen.Satisfies i (clean g) ↔ GraphDen.Satisfies i g :=
  exists_congr fun a => holds_iff d a g

/-- RDF 1.1 with datatype recognition. An ill-typed literal cannot be
made true by dropping the type assertion because the literal is retained. -/
def clean11 (g : Spec11.Graph11) : Spec11.Graph11 :=
  ⟨clean g.val,fun t ht => g.property t (subset _ ht)⟩

theorem rdfs11 {D : Spec11.DatatypeMap} {i : Spec11.DModel D}
    (hi : Spec11.Rdfs i) (g : Spec11.Graph11) :
    Spec11.TrueIn i (clean11 g) ↔ Spec11.TrueIn i g := by
  apply exists_congr
  intro a
  have d : i.iext (i.iIri rdfsDomain) (i.iIri rdfFirst) (i.iIri rdfList) :=
    hi.finite a ⟨.iri rdfFirst,rdfsDomain,.iri rdfList⟩
      (by change _ ∈ Spec11.schemaRows; decide)
  exact preserves g.val (fun t => Spec11.Defined D t.o ∧ TripleHolds i.toInterp a t)
    fun _ _ _ f _ => ⟨True.intro,hi.domain _ _ _ _ d f.2⟩

/-- RDF 1.2 uses a different model with partial term denotation. -/
theorem rdfs12 {D : Spec12.DatatypeMap} {i : Spec12.DModel D}
    (hi : Spec12.Rdfs i) (g : GraphDen) :
    Spec12.Satisfies i.toModel (clean g) ↔ Spec12.Satisfies i.toModel g := by
  apply exists_congr
  intro a
  obtain ⟨c,hc,d⟩ := hi.schema a ⟨.iri rdfFirst,rdfsDomain,.iri rdfList⟩
    (by change _ ∈ rdfsAxiomaticTriples; decide)
  cases Option.some.inj hc
  apply preserves g (Spec12.Holds i.toModel a)
  rintro s l z ⟨y,_,f⟩ _
  exact ⟨i.IS rdfList,rfl,hi.domain _ _ _ _ d f⟩

#print axioms idempotent
#print axioms holds_iff
#print axioms satisfies_iff
#print axioms rdfs11
#print axioms rdfs12

end L4Factoidal.OWL.RedundantListTypes
