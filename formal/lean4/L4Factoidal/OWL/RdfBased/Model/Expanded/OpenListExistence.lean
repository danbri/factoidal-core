/-
RDF Semantics (2004) §§3.1 and 4.1. Both rdf:first and rdf:rest
denote the type relation. They are properties and their sources
and targets are in the universal extension assigned to rdf:List.
All other RDF rows follow from the existing ground interpretation.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListExistence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList
open L4Factoidal.RDF Spec2004 JointDatatypes

section Rows
variable {M : Family} (lit : WfLiteral → U M)

/-- The two overridden names were both moved by ClassList. Therefore
every original name preserved by ClassList is still preserved here. -/
private theorem preserved {u : WfIri} (old : ClassList.denote (M := M) u = name u) :
    denote (M := M) u = name u := by
  refine (unchanged ?_ ?_).trans old
  · rintro rfl
    exact (by decide : pp 25 ≠ pp 24) (congrArg tag old)
  · rintro rfl
    exact (by decide : pp 26 ≠ pp 24) (congrArg tag old)

private theorem changed_row {s p b : WfIri} (h : (s,p,b) ∈ ClassList.changed) :
    (interp lit).iext (denote p) (denote s) (denote b) := by
  have domain := ((Expanded.relations lit).domain (prop 0) (cls 4)).mpr
    ⟨isProperty lit 0,isClass lit 4,fun x _ _ => universal lit x⟩
  have range := ((Expanded.relations lit).range (prop 0) (cls 4)).mpr
    ⟨isProperty lit 0,isClass lit 4,fun _ y _ => universal lit y⟩
  simp only [ClassList.changed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact isProperty lit 0
  · exact isProperty lit 0
  · exact universal lit nil
  · exact domain
  · exact domain
  · exact range
  · exact range

private theorem axiom_rows (G : GraphDen) (base : GraphDen.Satisfies (model M lit) G)
    (covered : ∀ t ∈ G, ∃ s p b, t = ⟨.iri s,p,.iri b⟩ ∧
      ((s,p,b) ∈ ClassList.changed ∨ (ClassList.denote (M := M) s = name s ∧
        ClassList.denote (M := M) p = name p ∧ ClassList.denote (M := M) b = name b))) :
    GraphDen.Satisfies (interp lit) G := by
  obtain ⟨a,holds⟩ := base
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,alt⟩ := covered t mem
  change (interp lit).iext (denote p) (denote s) (denote b)
  rcases alt with h | ⟨hs,hp,hb⟩
  · exact changed_row lit h
  · rw [preserved hs,preserved hp,preserved hb]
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
  have g := Expanded.ground o pair iri tags r accept lit P plain
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,g.plain,g.properties,
    axiom_rows lit _ g.axioms ?_,axiom_rows lit _ g.schemaAxioms ?_,
    g.member,g.faithful,?_,?_⟩
  · intro t mem
    obtain ⟨s,p,b,rfl,_⟩ := rdfAxioms_over mem
    refine ⟨s,p,b,rfl,?_⟩
    rcases (mem_rdfAxioms s p b).mp mem with fixed | ⟨idx,rfl,rfl⟩
    · exact ClassList.rows (List.mem_append_left _ fixed)
    · exact .inr ⟨ClassList.fixed_ordinal idx,rfl,rfl⟩
  · intro t mem
    obtain ⟨s,p,b,rfl,_⟩ := rdfsAxioms_over mem
    refine ⟨s,p,b,rfl,?_⟩
    rcases (mem_rdfsAxioms s p b).mp mem with fixed | ⟨idx,rest⟩
    · exact ClassList.rows (List.mem_append_right _ fixed)
    · rcases rest with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        exact .inr ⟨ClassList.fixed_ordinal idx,rfl,rfl⟩
  · intro u d hd
    have hu := ((source o iri tags).entry.mp hd).1
    exact (fixed_data (.inl ((standard o u).mp hu))).trans (g.named u d hd)
  · intro u d hd
    have hu := ((source o iri tags).entry.mp hd).1
    have eq : (J).iIri u = (I).iIri u := fixed_data (.inl ((standard o u).mp hu))
    rw [eq]
    exact g.datatype u d hd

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
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList
