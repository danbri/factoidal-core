/-
RDF Semantics (2004) §§3.1, 4.1 and OWL 2 RDF-Based Semantics (2012) §§4–5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The new rdf:rest must still be a property with domain and range
rdf:List. The datatype map and all other RDF and RDFS axiomatic
triples keep the interpretation of the class-list model.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListExistence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
open L4Factoidal.RDF Spec2004 JointDatatypes

section Rows
variable {M : Family} (lit : WfLiteral → U M)

private theorem changed_row {s p b : WfIri} (h : (s,p,b) ∈ changed) :
    (interp lit).iext (denote p) (denote s) (denote b) := by
  have propType := ClassList.isProperty lit 32
  have listType := ClassList.isClass lit 4
  simp only [changed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact propType
  · exact ((Expanded.relations lit).domain (prop 32) (cls 4)).mpr
      ⟨propType,listType,fun x _ _ => ClassList.universal lit x⟩
  · exact ((Expanded.relations lit).range (prop 32) (cls 4)).mpr
      ⟨propType,listType,fun _ y _ => ClassList.universal lit y⟩

private theorem axiom_rows (G : GraphDen) (base : GraphDen.Satisfies (ClassList.interp lit) G)
    (covered : ∀ t ∈ G, ∃ s p b, t = ⟨.iri s,p,.iri b⟩ ∧
      ((s,p,b) ∈ changed ∨ (denote (M := M) s = ClassList.denote s ∧
        denote (M := M) p = ClassList.denote p ∧ denote (M := M) b = ClassList.denote b))) :
    GraphDen.Satisfies (interp lit) G := by
  obtain ⟨a,holds⟩ := base
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,alt⟩ := covered t mem
  change (interp lit).iext (denote p) (denote s) (denote b)
  rcases alt with h | ⟨hs,hp,hb⟩
  · exact changed_row lit h
  · rw [hs,hp,hb]
    exact holds _ mem

end Rows

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "I" => ClassList.interp lit
local notation "J" => interp lit

include accept plain in
theorem ground : Ground D P J (realise o pair) := by
  have g := ClassList.ground o pair iri tags r accept lit P plain
  have same (u : WfIri) (h : (direct o).names u) : (J).iIri u = (I).iIri u := by
    have hu := (standard o u).mp h
    exact (fixed_data (.inl hu)).trans (ClassList.fixed_data (.inl hu)).symm
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,g.plain,g.properties,
    axiom_rows lit _ g.axioms ?_,axiom_rows lit _ g.schemaAxioms ?_,
    g.member,g.faithful,?_,?_⟩
  · intro t mem
    obtain ⟨s,p,b,rfl,_⟩ := rdfAxioms_over mem
    refine ⟨s,p,b,rfl,?_⟩
    rcases (mem_rdfAxioms s p b).mp mem with fixed | ⟨idx,rfl,rfl⟩
    · exact rows (List.mem_append_left _ fixed)
    · exact .inr ⟨fixed_ordinal idx,rfl,rfl⟩
  · intro t mem
    obtain ⟨s,p,b,rfl,_⟩ := rdfsAxioms_over mem
    refine ⟨s,p,b,rfl,?_⟩
    rcases (mem_rdfsAxioms s p b).mp mem with fixed | ⟨idx,rest⟩
    · exact rows (List.mem_append_right _ fixed)
    · rcases rest with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        exact .inr ⟨fixed_ordinal idx,rfl,rfl⟩
  · intro u d hd
    exact (same u ((source o iri tags).entry.mp hd).1).trans (g.named u d hd)
  · intro u d hd
    rw [same u ((source o iri tags).entry.mp hd).1]
    exact g.datatype u d hd

include accept plain in
theorem basis : Basis D P J (realise o pair) := by
  apply Standard.basis (S := source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground o pair iri tags r accept lit P plain)
  · intro u hu y
    have eq : (J).iIri u = name u := fixed_data (.inl ((standard o u).mp hu))
    rw [eq]
    exact values o pair lit u hu y
  · apply Standard.separate (source o iri tags)
    intro f g hf hg e
    change denote (M := family o pair) f = denote g at e
    rw [fixed_data (.inr hf),fixed_data (.inr hg),name_facet hf,name_facet hg] at e
    exact U.facet.inj e

#print axioms changed_row
#print axioms ground
#print axioms basis
end L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
