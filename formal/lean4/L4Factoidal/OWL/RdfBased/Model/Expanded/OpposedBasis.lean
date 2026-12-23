/-
RDF Semantics (2004) §§3.1, 4.1 and OWL 2 RDF-Based Semantics (2012) §§4–5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The RDF axioms, including those indexed by every positive integer,
avoid the resources whose rows changed in the restriction model.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListExistence
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedNames

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF Spec2004 JointDatatypes

section Rows
variable {M : Family}

/-- Preservation.
Says: all RDF and RDFS names avoid the exceptional rows.
Does not say: owl:onProperty retains its old extension. -/
private theorem safe_rdf {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    safe (tag (ClassList.denote (M := M) u)) := by
  have fixed : ∀ v ∈ Spec2004.rdfNames ++ rdfsNames,
      safe (tag (ClassList.denote (M := M) v)) := of_decide_eq_true rfl
  rcases h with (mem | ordinal) | mem
  · exact fixed u (List.mem_append_left _ mem)
  · rw [ClassList.fixed_ordinal ordinal,member_name ordinal,tag_prop]
    decide
  · exact fixed u (List.mem_append_right _ mem)

/-- Preservation.
Says: each of the two sets of axioms transfers as a graph.
Does not say: arbitrary true graphs transfer between interpretations. -/
private theorem axiom_rows (n : Numbers M) (lit : WfLiteral → U M) (G : GraphDen)
    (over : ∀ {t}, t ∈ G → IriTripleOver (fun u => rdfVocabulary u ∨ rdfsVocabulary u) t)
    (h : GraphDen.Satisfies (ClassList.interp lit) G) : GraphDen.Satisfies (interp n lit) G := by
  obtain ⟨a,holds⟩ := h
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,hs,hp,hb⟩ := over mem
  change (interp n lit).iext (denote p) (denote s) (denote b)
  rw [fixed_rdf hs,fixed_rdf hp,fixed_rdf hb]
  exact keep_row n (safe_rdf hs) (safe_rdf hp) (holds _ mem)

end Rows

variable (o : Options) (pair : XmlPair o) (n : Numbers (family o pair))
    (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "I" => ClassList.interp lit
local notation "N" => n
local notation "J" => interp N lit

include accept plain in
/-- Preservation.
Says: both sets of RDF axioms and the ground datatype requirements hold.
Does not say: these conditions alone suffice for OWL. -/
theorem ground : Ground D P J (realise o pair) := by
  have g := ClassList.ground o pair iri tags r accept lit P plain
  have same (u : WfIri) (h : (direct o).names u) : (J).iIri u = (I).iIri u := by
    have hu := (standard o u).mp h
    exact (fixed_data (.inl hu)).trans (ClassList.fixed_data (.inl hu)).symm
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,fun a ha => (membership n lit _ (cls 2) (by decide : cc 2 ≠ 35)).mpr (g.plain a ha),
    fun q _ _ e => (membership n lit _ (cls 1) (by decide : cc 1 ≠ 35)).mpr
      ((Expanded.classOf lit 1 q).mpr (typed n e)),
    axiom_rows N lit _ ?_ g.axioms,axiom_rows N lit _ ?_ g.schemaAxioms,
    (fun x hx => g.member x (old_type n lit hx)),g.faithful,?_,?_⟩
  · intro t mem
    obtain ⟨s,p,b,eq,hs,hp,hb⟩ := rdfAxioms_over mem
    exact ⟨s,p,b,eq,.inl hs,.inl hp,.inl hb⟩
  · intro t mem
    exact rdfsAxioms_over mem
  · intro u d hd
    exact (same u ((JointDatatypes.source o iri tags).entry.mp hd).1).trans (g.named u d hd)
  · intro u d hd
    rw [same u ((JointDatatypes.source o iri tags).entry.mp hd).1]
    exact (membership n lit _ (cls 3) (by decide : cc 3 ≠ 35)).mpr (g.datatype u d hd)

include accept plain in
/-- Witness.
Says: all standard OWL datatype and facet parameters can be supplied
for this assignment at either RDF 2004 reading.
Does not say: the conditions on OWL property extensions follow. -/
theorem basis : Basis D P J (realise o pair) := by
  apply Standard.basis (S := JointDatatypes.source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground o pair n iri tags r accept lit P plain)
  · intro u hu y
    have eq : (J).iIri u = name u := fixed_data (.inl ((standard o u).mp hu))
    rw [eq]
    apply (membership n lit y (name u) ?_).trans (values o pair lit u hu y)
    rw [name_datatype ((standard o u).mp hu)]
    exact (by decide : (41 : Point) ≠ 35)
  · apply Standard.separate (JointDatatypes.source o iri tags)
    intro f g hf hg e
    change denote (M := family o pair) f = denote g at e
    rw [fixed_data (.inr hf),fixed_data (.inr hg),name_facet hf,name_facet hg] at e
    exact U.facet.inj e

#print axioms safe_rdf
#print axioms axiom_rows
#print axioms ground
#print axioms basis
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
