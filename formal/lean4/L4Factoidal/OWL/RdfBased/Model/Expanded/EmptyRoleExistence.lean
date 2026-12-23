/-
OWL 2 RDF-Based Semantics §§4–5 (2012).
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The changed range row concerns property 15. No RDF or RDFS name
in the axiom tables denotes this property.
The proof applies at either RDF reading and either tuple option.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRoleProperties
import L4Factoidal.OWL.RdfBased.Model.Expanded.Existence

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
open L4Factoidal.RDF Spec2004 JointDatatypes

private theorem protected_iri {M : Family} {u : WfIri}
    (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    tag (name (M := M) u) ≠ pp 15 ∧ tag (name (M := M) u) ≠ pp 21 := by
  have safe : ∀ k ∈ Spec2004.rdfNames ++ rdfsNames, basePoint k ≠ pp 15 ∧ basePoint k ≠ pp 21 :=
    by decide +kernel
  have ordinary (mem : u ∈ Spec2004.rdfNames ++ rdfsNames) :
      tag (name (M := M) u) ≠ pp 15 ∧ tag (name (M := M) u) ≠ pp 21 := by
    unfold name
    split
    · simp only [tag]; decide
    split
    · simp only [tag]; decide
    split
    · simp only [tag]; decide
    · exact safe u mem
  rcases h with (mem | ordinal) | mem
  · exact ordinary (List.mem_append_left _ mem)
  · rw [member_name ordinal,tag_prop]
    decide
  · exact ordinary (List.mem_append_right _ mem)

variable (k : Mode)

private theorem keep_row {M : Family} {s p : WfIri} {y : U M}
    (hs : rdfVocabulary s ∨ rdfsVocabulary s) (hp : rdfVocabulary p ∨ rdfsVocabulary p)
    (h : relation (name p) (name s) y) : extension k (name p) (name s) y := by
  obtain ⟨a,b⟩ := protected_iri (M := M) hp
  rw [extension,if_neg b,if_neg a]
  split
  · rename_i hit
    have eq : name (M := M) p = prop 2 := pin hit (hit.symm ▸ (by decide : dup (pp 2) = false))
    rw [eq] at h
    have cert : ∀ i j : Point, i ≠ pp 15 → Rel (lo 2) i j → Rel rangeMask i j := by
      unfold Rel
      decide +kernel
    exact cert _ _ (protected_iri hs).1 ((ordinary (p := 2) (by decide) _ _).mp
      ((prop_edge (fun _ => nil) 2 _ _).mp h))
  · exact h

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "I" => model (family o pair) lit
local notation "J" => interp k lit

private theorem axiom_rows (G : GraphDen)
    (over : ∀ {t}, t ∈ G → IriTripleOver (fun u => rdfVocabulary u ∨ rdfsVocabulary u) t)
    (h : GraphDen.Satisfies I G) : GraphDen.Satisfies J G := by
  obtain ⟨a,holds⟩ := h
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,hs,hp,hb⟩ := over mem
  change (J).iext (denote k p) (denote k s) (denote k b)
  rw [fixed_rdf k hs,fixed_rdf k hp,fixed_rdf k hb]
  exact keep_row k hs hp (holds _ mem)

include accept plain in
theorem ground : Ground D P J (realise o pair) := by
  have g := Expanded.ground o pair iri tags r accept lit P plain
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,g.plain,
    fun q _ _ e => (classOf lit 1 q).mpr (typed k e),
    axiom_rows k o pair lit _ ?_ g.axioms,axiom_rows k o pair lit _ ?_ g.schemaAxioms,
    g.member,g.faithful,?_,?_⟩
  · intro t mem
    obtain ⟨s,p,b,eq,hs,hp,hb⟩ := rdfAxioms_over mem
    exact ⟨s,p,b,eq,.inl hs,.inl hp,.inl hb⟩
  · intro t mem
    exact rdfsAxioms_over mem
  · intro u d hd
    have hu := ((JointDatatypes.source o iri tags).entry.mp hd).1
    exact (fixed_data k (.inl ((standard o u).mp hu))).trans (g.named u d hd)
  · intro u d hd
    have hu := ((JointDatatypes.source o iri tags).entry.mp hd).1
    have eq : (J).iIri u = (I).iIri u := fixed_data k (.inl ((standard o u).mp hu))
    rw [eq]
    exact g.datatype u d hd

include accept plain in
theorem basis : Basis D P J (realise o pair) := by
  apply Standard.basis (S := JointDatatypes.source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground k o pair iri tags r accept lit P plain)
  · intro u hu y
    have eq : (J).iIri u = (I).iIri u := fixed_data k (.inl ((standard o u).mp hu))
    rw [eq]
    exact values o pair lit u hu y
  · apply Standard.separate (JointDatatypes.source o iri tags)
    intro f g hf hg e
    change denote (M := family o pair) k f = denote k g at e
    rw [fixed_data k (.inr hf),fixed_data k (.inr hg),name_facet hf,name_facet hg] at e
    exact U.facet.inj e

theorem laws (b : Basis D P J (realise o pair)) (multiple : Bool) : b.Laws multiple where
  empty := empty k lit
  vocabulary := vocabulary k lit multiple
  boolean := boolean k lit
  restrictions := restrictions k lit b.numbers
  atNil := atNil k lit
  relations := relations k lit
  properties := properties k lit

include accept plain in
theorem interpretation (multiple : Bool) :
    ∃ p, Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D (realise o pair))
      p (realise o pair) := by
  have b := basis k o pair iri tags r accept lit P plain
  exact ⟨_,(b.carrier (laws k o pair iri tags r lit P b multiple)).complete⟩

#print axioms ground
#print axioms basis
#print axioms laws
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
