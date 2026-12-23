/-
RDF Semantics (2004) §§3.1, 4.1 and OWL 2 RDF-Based Semantics (2012) §§4–5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The minimum witness uses the collection interpretation of rdf:first,
rdf:rest and rdf:List. Retain its RDF and RDFS axioms when changing
the extensions for cardinality, including the domain and range rows.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListExistence
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumBasis
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumNumbers
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
open L4Factoidal.RDF Spec2004 JointDatatypes
open MaximumRole (safe protected_iri keep_row)

section Rows
variable {M : Family}

/-- The seven axioms affected by the collection denotations also
avoid the rows changed by the minimum restriction. -/
private theorem lists {s p b : WfIri} (h : (s,p,b) ∈ ClassList.changed) :
    safe (tag (ClassList.denote (M := M) s)) ∧ safe (tag (ClassList.denote (M := M) p)) := by
  have first : safe (pp 25) := by decide
  have rest : safe (pp 26) := by decide
  have typeRow : safe (pp 0) := by decide
  have domainRow : safe (pp 1) := by decide
  have rangeRow : safe (pp 2) := by decide
  simp only [ClassList.changed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨first,typeRow⟩
  · exact ⟨rest,typeRow⟩
  · exact ⟨(by decide : safe 45),typeRow⟩
  · exact ⟨first,domainRow⟩
  · exact ⟨rest,domainRow⟩
  · exact ⟨first,rangeRow⟩
  · exact ⟨rest,rangeRow⟩

/-- The fixed tables and the unbounded family of container membership
properties account for all RDF and RDFS axiomatic triples. -/
private theorem axiom_rows (n : MaximumRole.Numbers M) (lit : WfLiteral → U M) (G : GraphDen)
    (over : ∀ {t}, t ∈ G → IriTripleOver (fun u => rdfVocabulary u ∨ rdfsVocabulary u) t)
    (rows : ∀ s p b, ⟨.iri s,p,.iri b⟩ ∈ G →
      (s,p,b) ∈ rdfRows ++ rdfsRows ∨
      (IsRdfMemberIri s ∧ ClassList.denote (M := M) p = name p))
    (h : GraphDen.Satisfies (ClassList.interp lit) G) : GraphDen.Satisfies (interp n lit) G := by
  obtain ⟨a,holds⟩ := h
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,hs,hp,hb⟩ := over mem
  change (interp n lit).iext (denote (spelling n) p) (denote (spelling n) s) (denote (spelling n) b)
  rw [fixed_rdf hs,fixed_rdf hp,fixed_rdf hb]
  have agreed : safe (tag (ClassList.denote (M := M) s)) ∧
      safe (tag (ClassList.denote (M := M) p)) := by
    rcases rows s p b mem with fixed | ⟨ordinal,pred⟩
    · rcases ClassList.rows (M := M) fixed with changed | ⟨src,pred,_⟩
      · exact lists changed
      rw [src,pred]
      exact ⟨protected_iri hs,protected_iri hp⟩
    rw [ClassList.fixed_ordinal ordinal,pred]
    exact ⟨protected_iri hs,protected_iri hp⟩
  exact keep_row n agreed.1 agreed.2 (holds _ mem)

end Rows

variable (o : Options) (pair : XmlPair o) (n : MaximumRole.Numbers (family o pair))
    (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "I" => ClassList.interp lit
local notation "N" => n
local notation "J" => interp N lit

include accept plain in
theorem ground : Ground D P J (realise o pair) := by
  have g := ClassList.ground o pair iri tags r accept lit P plain
  have same (u : WfIri) (h : (direct o).names u) : (J).iIri u = (I).iIri u := by
    have hu := (standard o u).mp h
    exact (fixed_data (.inl hu)).trans (ClassList.fixed_data (.inl hu)).symm
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,g.plain,
    fun q _ _ e => (classOf lit 1 q).mpr (MaximumRole.typed N e),
    axiom_rows N lit _ ?_ ?_ g.axioms,axiom_rows N lit _ ?_ ?_ g.schemaAxioms,
    g.member,g.faithful,?_,?_⟩
  · intro t mem
    obtain ⟨s,p,b,eq,hs,hp,hb⟩ := rdfAxioms_over mem
    exact ⟨s,p,b,eq,.inl hs,.inl hp,.inl hb⟩
  · intro s p b mem
    rcases (mem_rdfAxioms s p b).mp mem with fixed | ⟨idx,rfl,rfl⟩
    · exact .inl (List.mem_append_left _ fixed)
    · exact .inr ⟨idx,rfl⟩
  · intro t mem
    exact rdfsAxioms_over mem
  · intro s p b mem
    rcases (mem_rdfsAxioms s p b).mp mem with fixed | ⟨idx,rest⟩
    · exact .inl (List.mem_append_right _ fixed)
    · rcases rest with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact .inr ⟨idx,rfl⟩
  · intro u d hd
    exact (same u ((source o iri tags).entry.mp hd).1).trans (g.named u d hd)
  · intro u d hd
    rw [same u ((source o iri tags).entry.mp hd).1]
    exact g.datatype u d hd

include accept plain in
theorem basis : Basis D P J (realise o pair) := by
  apply Standard.basis (S := source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground o pair n iri tags r accept lit P plain)
  · intro u hu y
    have eq : (J).iIri u = name u := fixed_data (.inl ((standard o u).mp hu))
    rw [eq]
    exact values o pair lit u hu y
  · apply Standard.separate (source o iri tags)
    intro f g hf hg e
    change denote (M := family o pair) (spelling n) f = denote (spelling n) g at e
    rw [fixed_data (.inr hf),fixed_data (.inr hg),name_facet hf,name_facet hg] at e
    exact U.facet.inj e

#print axioms axiom_rows
#print axioms ground
#print axioms basis
end L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
