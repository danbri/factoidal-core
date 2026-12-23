/-
RDF Semantics (2004) §§3.1, 4.1 and OWL 2 RDF-Based Semantics (2012)
§§4–5. The collection interpretation changes the denotations of
rdf:first and rdf:rest. We recheck the seven RDF and RDFS axioms
involving them or rdf:List. The reference datatype map, facet meanings and all
container membership properties are preserved.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.Existence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
open L4Factoidal.RDF Spec2004 JointDatatypes

section Rows
variable {M : Family} (lit : WfLiteral → U M)

/-- This model takes rdf:List and rdfs:Resource to denote the same
universal class. Table 5.8 gives domain and range facts in both cases. -/
private theorem changed_row {s p b : WfIri} (h : (s,p,b) ∈ changed) :
    (interp lit).iext (denote p) (denote s) (denote b) := by
  have domain (k : Pred) : (interp lit).iext (denote RDFS.rdfsDomain) (prop k) (cls 4) :=
    ((Expanded.relations lit).domain (prop k) (cls 4)).mpr
      ⟨isProperty lit k,isClass lit 4,fun x _ _ => universal lit x⟩
  have range (k : Pred) : (interp lit).iext (denote RDFS.rdfsRange) (prop k) (cls 4) :=
    ((Expanded.relations lit).range (prop k) (cls 4)).mpr
      ⟨isProperty lit k,isClass lit 4,fun _ y _ => universal lit y⟩
  simp only [changed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact isProperty lit 25
  · exact isProperty lit 26
  · exact universal lit nil
  · exact domain 25
  · exact domain 26
  · exact range 25
  · exact range 26

private theorem axiom_rows (G : GraphDen) (base : GraphDen.Satisfies (model M lit) G)
    (covered : ∀ t ∈ G, ∃ s p b, t = ⟨.iri s,p,.iri b⟩ ∧
      ((s,p,b) ∈ changed ∨ (denote (M := M) s = name s ∧
        denote (M := M) p = name p ∧ denote (M := M) b = name b))) :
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
  have g := Expanded.ground o pair iri tags r accept lit P plain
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
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
