/-
OWL 2 Mapping to RDF Graphs (2012), §2.1, Table 1.
OWL 2 RDF-Based Semantics (2012), §§4.1 and 5.7, Table 5.7.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Semantic_Conditions_for_Datatype_Restrictions

Select the property and value of each written facet edge. The RDF
truth condition already places its predicate in IP. No assumption
about which datatype map is in force enters the selection.
-/
import L4Factoidal.OWL.RdfBased.ForwardListConsequences

namespace L4Factoidal.OWL.RdfBased.ForwardFacets
open L4Factoidal.RDF Spec2004 Mapping.ForwardLists VocabularyTables RL

variable {i : RDF.Interp} {v : Vocabulary} {l : Assignment i}
    {f : BnodeAssignment i.idom} {n : Nat → BNodeId} {d : WfIri}
    {fs : List (WfIri × Typed)} {F : Facets i}

/-- One instance of the antecedent of Table 5.7, retaining positional
correspondence even for repeated pairs or co-denoting nodes. -/
structure Selection (l : Assignment i) (f : BnodeAssignment i.idom) (v : Vocabulary)
    (n : Nat → BNodeId) (d : WfIri) (fs : List (WfIri × Typed)) where
  nodes : List i.idom
  len : nodes.length = fs.length
  seq : SeqIs i (l.object f (Mapping.FacetSequence.head (facetCells n) fs)) nodes
  base : i.iext (i.iIri owlOnDatatype) (f (n 1)) (i.iIri d)
  decl : i.iext (i.iIri owlWithRestrictions) (f (n 1))
    (l.object f (Mapping.FacetSequence.head (facetCells n) fs))
  positions : ∀ j : Fin nodes.length, let a := fs.get (j.cast len)
    v.iri a.1 ∧ v.typed a.2 ∧ icext i (i.iIri a.1) (i.iIri RDFS.rdfProperty) ∧
      i.iext (i.iIri a.1) (nodes.get j) (l.typed a.2)

/-- Guard construction.
Says: the generated RDF statements witness a simultaneous choice of the
written properties and arguments at the corresponding list positions.
Does not say: any other simultaneous choice is impossible. -/
theorem selection (ok : ForwardLists.Meets l f v (datatypeRestriction n d fs)) :
    Nonempty (Selection l f v n d fs) := by
  obtain ⟨ys,seq,len,pairs⟩ := Mapping.FacetSequence.realise_positions
    (cell := facetCells n) (fs := fs) (l := l) (f := f) (v := v)
    (fun u hu => ok u (.inr (.inr (.inr hu))))
  refine ⟨ys,len,seq,(ok _ (.inr (.inl rfl))).2.2,(ok _ (.inr (.inr (.inl rfl)))).2.2,?_⟩
  intro j
  apply pairs
  have bound : j.val < (ys.zip fs).length := by
    simpa only [List.length_zip,← len,Nat.min_self] using j.isLt
  exact List.mem_iff_getElem.mpr ⟨j.val,bound,List.getElem_zip⟩

/-- The denoted pairs belong to IFS. The resulting datatype extension is
the intersection of the base extension and the IF2V constraints. -/
def WrittenExtension (l : Assignment i) (F : Facets i) (z base : i.idom)
    (fs : List (WfIri × Typed)) : Prop :=
  (∀ a ∈ fs, icext i (i.iIri a.1) (i.iIri owlDatatypeProperty) ∧
    icext i (l.typed a.2) (i.iIri RDFS.rdfsLiteral) ∧ F.IFS base (i.iIri a.1) (l.typed a.2)) ∧
  ∀ x, icext i x z ↔ icext i x base ∧ ∀ a ∈ fs, F.IF2V base (i.iIri a.1) (l.typed a.2) x

namespace Selection
variable (w : Selection l f v n d fs)

def entry (j : Fin w.nodes.length) := fs.get (j.cast w.len)
def property (j : Fin w.nodes.length) := i.iIri (w.entry j).1
def value (j : Fin w.nodes.length) := l.typed (w.entry j).2

/-- The conclusion of Table 5.7 for this selection alone. -/
def Instance (F : Facets i) : Prop :=
  (∀ j, icext i (w.property j) (i.iIri owlDatatypeProperty) ∧
    icext i (w.value j) (i.iIri RDFS.rdfsLiteral) ∧ F.IFS (i.iIri d) (w.property j) (w.value j)) ∧
  ∀ x, icext i x (f (n 1)) ↔ icext i x (i.iIri d) ∧
    ∀ j, F.IF2V (i.iIri d) (w.property j) (w.value j) x

/-- Instantiation.
Says: the printed table applies to the selected facet edges.
Does not say: only these edges fall under its property guard. -/
theorem of_table (table : FacetTable i F) : w.Instance F :=
  table _ _ _ w.nodes w.seq w.base w.decl w.property w.value
    (fun j => (w.positions j).2.2.1) (fun j => (w.positions j).2.2.2)

private theorem all_iff (P : WfIri × Typed → Prop) :
    (∀ j, P (w.entry j)) ↔ ∀ a ∈ fs, P a := by
  constructor
  · intro h a mem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact h (j.cast w.len.symm)
  · exact fun h j => h _ (List.get_mem ..)

/-- Exact extension for a single instance.
Says: the instance at the written edges suffices for the entire intersection.
Does not say: IFS membership selects a unique IRI for a facet resource. -/
theorem extension_of_instance (hit : w.Instance F) :
    WrittenExtension l F (f (n 1)) (i.iIri d) fs := by
  constructor
  · exact (w.all_iff _).mp hit.1
  · intro x
    exact (hit.2 x).trans (and_congr_right fun _ =>
      w.all_iff fun a => F.IF2V (i.iIri d) (i.iIri a.1) (l.typed a.2) x)
end Selection

/-- Forward mapping consequence.
Says: under Table 5.7 the mapped restriction denotes exactly the base
values satisfying every written facet constraint.
Does not say: the graph has a model for a specified datatype map. -/
theorem written_extension (table : FacetTable i F)
    (ok : ForwardLists.Meets l f v (datatypeRestriction n d fs)) :
    WrittenExtension l F (f (n 1)) (i.iIri d) fs := by
  obtain ⟨w⟩ := selection ok
  exact w.extension_of_instance (w.of_table table)

#print axioms selection
#print axioms Selection.of_table
#print axioms Selection.extension_of_instance
#print axioms written_extension
end L4Factoidal.OWL.RdfBased.ForwardFacets
