/-
OWL 2 RDF-Based Semantics §§4–5 (2012).
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Preserve the RDF and RDFS axioms. Although the extensions of both
domain and range have changed, the changes are confined to subjects
outside the axiomatic triples.
The proof applies at either RDF reading and either tuple option.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumNumbers
import L4Factoidal.OWL.RdfBased.Model.Expanded.Existence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
open L4Factoidal.RDF Spec2004 JointDatatypes

def safe (i : Point) : Prop :=
  i ≠ pp 15 ∧ i ≠ pp 17 ∧ i ≠ pp 21 ∧ i ≠ pp 22 ∧ i ≠ pp 33
instance (i : Point) : Decidable (safe i) := by unfold safe; infer_instance

theorem protected_iri {M : Family} {u : WfIri}
    (h : rdfVocabulary u ∨ rdfsVocabulary u) : safe (tag (name (M := M) u)) := by
  have cert : ∀ k ∈ Spec2004.rdfNames ++ rdfsNames, safe (basePoint k) := by decide +kernel
  have ordinary (mem : u ∈ Spec2004.rdfNames ++ rdfsNames) :
      safe (tag (name (M := M) u)) := by
    unfold name
    split
    · simp only [tag]; decide
    split
    · simp only [tag]; decide
    split
    · simp only [tag]; decide
    · exact cert u mem
  rcases h with (mem | ordinal) | mem
  · exact ordinary (List.mem_append_left _ mem)
  · rw [member_name ordinal,tag_prop]
    decide
  · exact ordinary (List.mem_append_right _ mem)

theorem keep_row {M : Family} (n : Numbers M) {s p y : U M}
    (hs : safe (tag s)) (hp : safe (tag p))
    (h : relation p s y) : extension n p s y := by
  obtain ⟨a,b,c,d,other⟩ := hp
  have miss := hs.2.1
  rw [extension,if_neg c,if_neg d,replaceRow,if_neg other]
  split
  · rename_i hit
    have eq : p = prop 1 := pin hit (hit.symm ▸ (by decide : dup (pp 1) = false))
    rw [eq] at h
    have cert : ∀ i j : Point, i ≠ pp 17 → Rel (lo 1) i j → Rel domainMask i j := by
      unfold Rel
      decide +kernel
    exact cert _ _ miss ((ordinary (p := 1) (by decide) _ _).mp
      ((prop_edge (fun _ => nil) 1 _ _).mp h))
  split
  · rename_i hit
    have eq : p = prop 2 := pin hit (hit.symm ▸ (by decide : dup (pp 2) = false))
    rw [eq] at h
    have cert : ∀ u : Layout, ∀ i j : Point, i ≠ pp 33 → Rel (lo 2) i j → Rel (rangeMask u) i j := by
      intro u
      unfold Rel
      cases u <;> decide +kernel
    exact ⟨cert n.layout _ _ hs.2.2.2.2 ((ordinary (p := 2) (by decide) _ _).mp
      ((prop_edge (fun _ => nil) 2 _ _).mp h)),fun e => (miss (congrArg tag e)).elim⟩
  exact h

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "I" => model (family o pair) lit

private theorem axiom_rows (n : Numbers (family o pair)) (G : GraphDen)
    (over : ∀ {t}, t ∈ G → IriTripleOver (fun u => rdfVocabulary u ∨ rdfsVocabulary u) t)
    (h : GraphDen.Satisfies I G) : GraphDen.Satisfies (interp n lit) G := by
  obtain ⟨a,holds⟩ := h
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,hs,hp,hb⟩ := over mem
  change (interp n lit).iext (denote p n.layout) (denote s n.layout) (denote b n.layout)
  rw [fixed_rdf hs n.layout,fixed_rdf hp n.layout,fixed_rdf hb n.layout]
  exact keep_row n (protected_iri hs) (protected_iri hp) (holds _ mem)

include accept plain in
theorem ground (n : Numbers (family o pair) := numbers o pair) : Ground D P (interp n lit) (realise o pair) := by
  have g := Expanded.ground o pair iri tags r accept lit P plain
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,g.plain,
    fun q _ _ e => (classOf lit 1 q).mpr (typed n e),
    axiom_rows o pair lit n _ ?_ g.axioms,axiom_rows o pair lit n _ ?_ g.schemaAxioms,
    g.member,g.faithful,?_,?_⟩
  · intro t mem
    obtain ⟨s,p,b,eq,hs,hp,hb⟩ := rdfAxioms_over mem
    exact ⟨s,p,b,eq,.inl hs,.inl hp,.inl hb⟩
  · intro t mem
    exact rdfsAxioms_over mem
  · intro u d hd
    have hu := ((source o iri tags).entry.mp hd).1
    exact (fixed_data (.inl ((standard o u).mp hu)) n.layout).trans (g.named u d hd)
  · intro u d hd
    have hu := ((source o iri tags).entry.mp hd).1
    have eq : (interp n lit).iIri u = (I).iIri u := fixed_data (.inl ((standard o u).mp hu)) n.layout
    rw [eq]
    exact g.datatype u d hd

include accept plain in
theorem basis (n : Numbers (family o pair) := numbers o pair) : Basis D P (interp n lit) (realise o pair) := by
  apply Standard.basis (S := source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground o pair iri tags r accept lit P plain n)
  · intro u hu y
    have eq : (interp n lit).iIri u = (I).iIri u := fixed_data (.inl ((standard o u).mp hu)) n.layout
    rw [eq]
    exact values o pair lit u hu y
  · apply Standard.separate (source o iri tags)
    intro f g hf hg e
    change denote (M := family o pair) f n.layout = denote g n.layout at e
    rw [fixed_data (.inr hf) n.layout,fixed_data (.inr hg) n.layout,name_facet hf,name_facet hg] at e
    exact U.facet.inj e

#print axioms ground
#print axioms basis
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
