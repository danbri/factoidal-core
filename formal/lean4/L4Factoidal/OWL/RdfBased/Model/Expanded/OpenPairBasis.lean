/-
RDF Semantics (2004) §§3.1, 4.1, 5.1 and OWL 2 RDF-Based Semantics (2012) §§4–5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Recheck the list rows and the rows involving rdfs:Literal and
rdfs:Datatype. The number relation and the other RDF axioms are
those of the minimum witness. The supplied datatype map fixes
the value spaces of the mapped datatypes throughout.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumBasis
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumTables

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
open L4Factoidal.RDF Spec2004 JointDatatypes

section Rows
variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "K" => MinimumRole.interp n lit
local notation "J" => interp n lit

/-- RDF and RDFS list axioms.
Says: the chosen first and rest relations have the required domains and ranges.
Does not say: either relation is functional. -/
private theorem list_row {s p b : WfIri} (h : (s,p,b) ∈ ClassList.changed) :
    (J).iext (denote p) (denote s) (denote b) := by
  have domain (k : Pred) := ((MinimumRole.relations n lit).domain (prop k) (cls 4)).mpr
    ⟨ClassList.isProperty lit k,ClassList.isClass lit 4,fun x _ _ => ClassList.universal lit x⟩
  have range (k : Pred) := ((MinimumRole.relations n lit).range (prop k) (cls 4)).mpr
    ⟨ClassList.isProperty lit k,ClassList.isClass lit 4,fun _ y _ => ClassList.universal lit y⟩
  simp only [ClassList.changed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ClassList.isProperty lit 13
  · exact ClassList.isProperty lit 0
  · exact ClassList.universal lit nil
  · exact domain 13
  · exact domain 0
  · exact range 13
  · exact range 0

/-- RDFS datatype axioms.
Says: the affected axioms still hold with every resource in the literal domain.
Does not say: every resource belongs to a mapped datatype. -/
private theorem datatype_row {s p b : WfIri} (h : (s,p,b) ∈ AllValues.changed) :
    (J).iext (AllValues.denote p) (AllValues.denote s) (AllValues.denote b) := by
  have r := MinimumRole.relations n lit
  have range := (r.range (prop 14) (cls 4)).mpr
    ⟨ClassList.isProperty lit 14,ClassList.isClass lit 4,fun _ y _ => ClassList.universal lit y⟩
  have v := MinimumRole.vocabulary n lit false
  have xml := (v.parts.datatype _ (v.datatypes rdfXMLLiteral (by decide))).1
  simp only [AllValues.changed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact range
  · exact range
  · exact xml
  · exact (r.subClassOf _ (cls 4)).mpr
      ⟨xml,ClassList.isClass lit 4,fun x _ => ClassList.universal lit x⟩
  · exact (r.subClassOf (cls 0) (cls 0)).mpr
      ⟨ClassList.isClass lit 0,ClassList.isClass lit 0,fun _ e => e⟩

/-- Transport of the RDF and RDFS axioms.
Says: the changed names preserve both axiom graphs, including every rdf:_n.
Does not say: an arbitrary graph is preserved by this change. -/
private theorem axiom_rows (G : GraphDen) (base : GraphDen.Satisfies K G)
    (covered : ∀ t ∈ G, ∃ s p b, t = ⟨.iri s,p,.iri b⟩ ∧
      (rdfVocabulary s ∨ rdfsVocabulary s) ∧ (rdfVocabulary p ∨ rdfsVocabulary p) ∧
      (rdfVocabulary b ∨ rdfsVocabulary b) ∧
      ((s,p,b) ∈ rdfRows ++ rdfsRows ∨
        (denote (M := M) s = (K).iIri s ∧ denote p = (K).iIri p ∧ denote b = (K).iIri b))) :
    GraphDen.Satisfies J G := by
  obtain ⟨a,holds⟩ := base
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,src,pred,obj,alt⟩ := covered t mem
  change (J).iext (denote p) (denote s) (denote b)
  rcases alt with fixed | ⟨hs,hp,hb⟩
  · rcases rows (M := M) fixed with lists | ⟨hs,hp,hb⟩
    · exact list_row n lit lists
    rw [hs,hp,hb]
    rcases AllValues.rows (M := M) fixed with changed | ⟨es,ep,eb⟩
    · exact datatype_row n lit changed
    rw [es,ep,eb]
    rw [← MinimumRole.fixed_rdf (k := MinimumRole.spelling n) src,
        ← MinimumRole.fixed_rdf (k := MinimumRole.spelling n) pred,
        ← MinimumRole.fixed_rdf (k := MinimumRole.spelling n) obj]
    exact holds _ mem
  · rw [hs,hp,hb]
    exact holds _ mem

end Rows

variable (o : Options) (pair : XmlPair o) (n : MaximumRole.Numbers (family o pair))
    (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "K" => MinimumRole.interp n lit
local notation "J" => interp n lit

include accept plain in
/-- Ground interpretation for the shared datatype map.
Says: the embedding and the resource interpretation satisfy the ground obligations.
Does not say: a graph with arbitrary typed literals is covered. -/
theorem ground : Ground D P J (realise o pair) := by
  have g := MinimumRole.ground o pair n iri tags r accept lit P plain
  have ordinal {u : WfIri} (idx : IsRdfMemberIri u) : denote u = (K).iIri u :=
    (fixed_ordinal idx).trans ((AllValues.fixed_ordinal idx).trans
      (MinimumRole.fixed_rdf (.inl (.inr idx))).symm)
  have same (u : WfIri) (h : (direct o).names u) : (J).iIri u = (K).iIri u := by
    have hu := (standard o u).mp h
    exact (fixed_data (.inl hu)).trans (MinimumRole.fixed_data (.inl hu)).symm
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,
    fun _ _ => ClassList.universal lit _,g.properties,
    axiom_rows n lit _ g.axioms ?_,axiom_rows n lit _ g.schemaAxioms ?_,
    g.member,g.faithful,?_,?_⟩
  · intro t mem
    obtain ⟨s,p,b,rfl,hs,hp,hb⟩ := rdfAxioms_over mem
    refine ⟨s,p,b,rfl,.inl hs,.inl hp,.inl hb,?_⟩
    rcases (mem_rdfAxioms s p b).mp mem with fixed | ⟨idx,rfl,rfl⟩
    · exact .inl (List.mem_append_left _ fixed)
    · exact .inr ⟨ordinal idx,rfl,rfl⟩
  · intro t mem
    obtain ⟨s,p,b,rfl,hs,hp,hb⟩ := rdfsAxioms_over mem
    refine ⟨s,p,b,rfl,hs,hp,hb,?_⟩
    rcases (mem_rdfsAxioms s p b).mp mem with fixed | ⟨idx,rest⟩
    · exact .inl (List.mem_append_right _ fixed)
    · rcases rest with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        exact .inr ⟨ordinal idx,rfl,rfl⟩
  · intro u d hd
    exact (same u ((source o iri tags).entry.mp hd).1).trans (g.named u d hd)
  · intro u d hd
    rw [same u ((source o iri tags).entry.mp hd).1]
    exact ((MinimumRole.vocabulary n lit false).parts.datatype _ (g.datatype u d hd)).1

include accept plain in
/-- Datatype witness.
Says: all required value spaces and facet names are realised in this interpretation.
Does not say: the graph has a satisfying blank node assignment. -/
theorem basis : Basis D P J (realise o pair) := by
  apply Standard.basis (S := source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground o pair n iri tags r accept lit P plain)
  · intro u hu y
    have eq : (J).iIri u = name u := fixed_data (.inl ((standard o u).mp hu))
    rw [eq]
    exact values o pair lit u hu y
  · apply Standard.separate (source o iri tags)
    intro f g hf hg e
    change denote (M := family o pair) f = denote g at e
    rw [fixed_data (.inr hf),fixed_data (.inr hg),name_facet hf,name_facet hg] at e
    exact U.facet.inj e

#print axioms ground
#print axioms basis
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
