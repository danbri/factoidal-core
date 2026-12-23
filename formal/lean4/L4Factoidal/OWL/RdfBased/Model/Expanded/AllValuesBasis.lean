/-
RDF Semantics (2004) §§3.1, 4.1, 5.1 and OWL 2 RDF-Based
Semantics (2012) §§4–5. Recheck the five RDFS rows involving
rdfs:Literal or rdfs:Datatype. The mapped datatypes still have
their specified extensions. Model.scope admits a typed literal
only when its datatype is mapped and its lexical form is valid.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListExistence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
open L4Factoidal.RDF Spec2004 JointDatatypes

section Rows
variable {M : Family} (lit : WfLiteral → U M)
local notation "K" => ClassList.interp lit

private theorem changed_row {s p b : WfIri} (h : (s,p,b) ∈ changed) :
    (interp lit).iext (denote p) (denote s) (denote b) := by
  have range : (K).iext (denote RDFS.rdfsRange) (prop 14) (cls 4) :=
    ((Expanded.relations lit).range (prop 14) (cls 4)).mpr
      ⟨ClassList.isProperty lit 14,ClassList.isClass lit 4,fun _ y _ => ClassList.universal lit y⟩
  have v := ClassList.vocabulary lit false
  have xml := (v.parts.datatype _ (v.datatypes rdfXMLLiteral (by decide))).1
  simp only [changed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact range
  · exact range
  · exact xml
  · exact ((Expanded.relations lit).subClassOf _ (cls 4)).mpr
      ⟨xml,ClassList.isClass lit 4,fun x _ => ClassList.universal lit x⟩
  · exact ((Expanded.relations lit).subClassOf (cls 0) (cls 0)).mpr
      ⟨ClassList.isClass lit 0,ClassList.isClass lit 0,fun _ e => e⟩

private theorem axiom_rows (G : GraphDen) (base : GraphDen.Satisfies K G)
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
local notation "I" => model (family o pair) lit
local notation "J" => interp lit

include accept plain in
theorem ground : Ground D P J (realise o pair) := by
  have g := ClassList.ground o pair iri tags r accept lit P plain
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,
    fun _ _ => ClassList.universal lit _,g.properties,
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
    have hu := ((source o iri tags).entry.mp hd).1
    have mem := (standard o u).mp hu
    exact (fixed_data (.inl mem)).trans ((ClassList.fixed_data (.inl mem)).symm.trans (g.named u d hd))
  · intro u d hd
    have hu := ((source o iri tags).entry.mp hd).1
    have eq : (J).iIri u = (I).iIri u := fixed_data (.inl ((standard o u).mp hu))
    rw [eq]
    have v := Expanded.vocabulary lit false
    exact (v.parts.datatype _ (v.datatypes u ((standard o u).mp hu))).1

include accept plain in
theorem basis : Basis D P J (realise o pair) := by
  apply Standard.basis (S := source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground o pair iri tags r accept lit P plain)
  · intro u hu y
    have eq : (J).iIri u = (I).iIri u := fixed_data (.inl ((standard o u).mp hu))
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
end L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
