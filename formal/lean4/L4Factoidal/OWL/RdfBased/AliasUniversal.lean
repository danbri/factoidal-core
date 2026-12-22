/-
A simplification for a particular OWL 2 RDF-Based model. Declarations
of ontology headers and named individuals require no choice of name
or blank-node assignment in this model. In the general semantics the
classes need not have a universal extension.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.OWL.RdfBased.Model.Expanded.Shapes
import L4Factoidal.OWL.RdfBased.AliasSearch

namespace L4Factoidal.OWL.RdfBased.AliasUniversal
open L4Factoidal.RDF RL Model.Expanded
open VocabularyTables (owlNamedIndividual owlOntology)

/-- Only the alias search uses this projection. Inputs to the IRI,
term, vocabulary and omission checks are the original triples. -/
def automatic (t : Triple) : Bool :=
  decide (t.p = rdfType ∧ (t.o = .iri owlOntology ∨ t.o = .iri owlNamedIndividual ∨
    t.o = .iri owlThing ∨ t.o = .iri RDFS.rdfsResource))

def residual (xs : List Triple) := xs.filter fun t => !automatic t

theorem residual_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    ∀ t, t ∈ residual xs ↔ t ∈ residual ys := by
  simp only [residual,List.mem_filter,same,implies_true]

theorem resource {xs : List Triple} (h : SharedRestrictionCheck.resourceOnly xs = true) :
    SharedRestrictionCheck.resourceOnly (residual xs) = true :=
  List.all_eq_true.mpr fun t ht => List.all_eq_true.mp h t (List.mem_filter.mp ht).1

/-- The same assignment witnesses every original triple. In particular,
a blank node mentioned in a declaration can also have other uses. -/
theorem restore {M : Family} (lit : WfLiteral → U M) {xs : List Triple}
    (f : Rename.Change) (a : BnodeAssignment (U M))
    (h : GraphDen.HoldsAll (Rename.rename (model M lit) f) a (.ofList (residual xs))) :
    GraphDen.HoldsAll (Rename.rename (model M lit) f) a (.ofList xs) := by
  rintro ⟨s,p,o⟩ mem
  by_cases free : automatic ⟨s,p,o⟩ = true
  · simp only [automatic,decide_eq_true_eq] at free
    have universal (x : U M) := (classOf lit 4 x).mpr (all_members x)
    rcases free with ⟨rfl,rfl | rfl | rfl | rfl⟩ <;>
      exact universal (denotSubject (Rename.rename (model M lit) f) a s)
  · exact h _ (List.mem_filter.mpr ⟨mem,by simpa using free⟩)

#print axioms restore
#print axioms residual_congr
end L4Factoidal.OWL.RdfBased.AliasUniversal
