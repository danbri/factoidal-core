/-
A sufficient check for an OWL 2 RDF-Based Table 5.7 clash at the
joint datatype map. The proof applies to every RDF 2004 preimage,
including graphs with plain and explicitly typed strings together.
-/
import L4Factoidal.OWL.RdfBased.ProjectedSequence
import L4Factoidal.OWL.RdfBased.JointRestrictions
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.EnumerationCheck

namespace L4Factoidal.OWL.RdfBased.JointRestrictionCheck
open L4Factoidal.RDF Spec2004 RL VocabularyTables

/-- One nonempty reading suffices. The list items do not need to
carry a known facet predicate. Table 5.7 quantifies over IP. -/
def Pattern (g : GraphDen) : Prop :=
  ∃ z d s x xs, d ∈ datatypeNames ∧ (⟨z,owlOnDatatype,.iri d⟩ : Triple) ∈ g ∧
    (⟨z,owlWithRestrictions,s⟩ : Triple) ∈ g ∧ RL.Collection g s (x :: xs)

theorem inconsistent (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {g : Graph2004} {pg : g.Projectable} (hit : Pattern (g.project pg)) :
    ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  rintro sat
  obtain ⟨_,i,l,_,_,sem,_,a,holds⟩ := Rdf2004.consistent_singleton.mp sat
  obtain ⟨z,d,s,x,xs,named,base,decl,read⟩ := hit
  obtain ⟨u,pu,eu,hu⟩ := ProjectedSequence.edge holds base
  obtain ⟨v,pv,ev,hv⟩ := ProjectedSequence.edge holds decl
  obtain ⟨vs,len,seq⟩ := ProjectedSequence.sequence holds read v pv ev
  rw [ProjectedSequence.resource (s := .iri d) eu] at hu
  have empty := JointDatatypes.only_empty o iri tag r sem named hu hv seq
  simp [empty] at len

private def scan (xs : List Triple) : Bool :=
  xs.any fun base => base.p == owlOnDatatype && datatypeNames.any (fun d => base.o == .iri d) &&
    xs.any fun rest => rest.p == rdfRest &&
      decide ((⟨base.s,owlWithRestrictions,rest.s.toTerm⟩ : Triple) ∈ xs) &&
      xs.any (fun first => first.s == rest.s && first.p == rdfFirst) &&
      EnumerationCheck.hasReading xs rest.o

theorem scan_iff (xs : List Triple) : scan xs = true ↔ Pattern (.ofList xs) := by
  simp only [scan,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    EnumerationCheck.hasReading_iff]
  constructor
  · rintro ⟨⟨z,p,o⟩,base,⟨rfl,d,named,rfl⟩,⟨n,q,t⟩,rest,
      ⟨⟨rfl,decl⟩,⟨m,f,x⟩,first,rfl,rfl⟩,es,tail⟩
    exact ⟨z,d,_,x,es,named,base,decl,.cons first rest tail⟩
  · rintro ⟨z,d,_,_,_,named,base,decl,read⟩
    cases read with
    | @cons n x t es first rest tail =>
      exact ⟨_,base,⟨rfl,d,named,rfl⟩,_,rest,⟨⟨rfl,decl⟩,_,first,rfl,rfl⟩,_,tail⟩

def check (xs : List Triple) : Bool := AliasProjection.compatible xs && scan xs

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,scan_iff,AliasProjection.compatible_congr same,
    GraphDen.ofList_eq_iff.mpr same]

theorem sound (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {xs : List Triple} (ok : check xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  obtain ⟨compatible,hit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg eq
  apply inconsistent o iri tag r multiple (pg := pg)
  rw [eq]
  exact (scan_iff xs).mp hit

#print axioms inconsistent
#print axioms scan_iff
#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.RdfBased.JointRestrictionCheck
