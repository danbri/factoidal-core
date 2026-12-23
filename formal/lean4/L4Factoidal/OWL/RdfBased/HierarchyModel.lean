/-
Completeness of ground type paths for a restricted OWL RDF-Based
fragment. This is a theorem about the joint datatype interpretations,
using the sufficient model construction in ImportFragmentModel.
It is independent of any search procedure or particular test.
-/
import L4Factoidal.OWL.RdfBased.TypePaths
import L4Factoidal.OWL.RdfBased.ImportFragmentModel

namespace L4Factoidal.OWL.RdfBased.ImportFragment
open L4Factoidal.RDF Spec2004 RL Rdf2004
open AliasInput (input)
open VocabularyTables (owlImports owlOntology)

variable {x c : WfIri} {gs : Collection}

/-- Ordinary type assertions have one subject. Class and ontology
declarations, imports and arbitrary subclass edges may use other names.
No bound on the number of documents, classes or cycles is imposed. -/
structure Hierarchy (gs : Collection) (x : WfIri) : Prop where
  admitted : Accepts (fun _ => false) gs
  subject : ∀ g, gs g → ∀ a u, g ⟨.iri a,rdfType,.iri u⟩ → Rename.keep u = false → a = x

/-- In the separating model, a class with a path denotes the entire
domain. Every other ordinary class denotes the empty set. -/
private noncomputable def emptyClass (gs : Collection) (x u : WfIri) : Bool := by
  classical
  exact decide (¬ TypePath gs x u)

private theorem universal {u : WfIri} :
    emptyClass gs x u = false ↔ TypePath gs x u := by
  classical
  simp [emptyClass]

private theorem separates (h : Hierarchy gs x) : Accepts (emptyClass gs x) gs := by
  intro g mem t inGraph
  have ok := h.admitted g mem t inGraph
  obtain ⟨a,p,u⟩ := t
  cases a <;> cases u <;> simp only [row,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  all_goals try contradiction
  rename_i a u
  refine ⟨ok.1,?_⟩
  rcases ok.2 with imp | ont | cls | ⟨rfl,sa,su,_⟩ | ⟨rfl,free,_⟩
  · exact .inl imp
  · exact .inr (.inl ont)
  · exact .inr (.inr (.inl cls))
  · refine .inr (.inr (.inr (.inl ⟨rfl,sa,su,?_⟩)))
    cases e : emptyClass gs x a with
    | true => exact .inl rfl
    | false => exact .inr (universal.mpr (.step (universal.mp e) mem inGraph))
  · have eq := h.subject g mem a u inGraph free
    subst a
    exact .inr (.inr (.inr (.inr ⟨rfl,free,universal.mpr (.fact mem inGraph)⟩)))

variable {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
local notation "Joint" => JointDatatypes.rdf o AliasJoint.admitted tag r

include pair

/-- Even if the assertion is absent, the same datatype specification
allows a model of the assertion. This is the extra negative-test
obligation. -/
theorem Hierarchy.models (h : Hierarchy gs x) (hx : input x = true)
    (hc : input c = true) (free : Rename.keep c = false) :
    Rdf2004.Consistent Joint multiple gs ∧
    Rdf2004.Consistent Joint multiple (· = assertion x c) := by
  refine ⟨consistent pair tag r multiple h.admitted,?_⟩
  apply goal_consistent (bottom := fun _ => true) pair tag r multiple
  simp only [rejects,hx,hc,free,Bool.not_false,Bool.and_self]

/-- Within this fragment, a missing path really does imply
non-entailment. This argument does not use saturation or finiteness. -/
theorem Hierarchy.entails_iff (h : Hierarchy gs x) (hx : input x = true)
    (hc : input c = true) (free : Rename.keep c = false) :
    Rdf2004.Entails Joint multiple gs (· = assertion x c) ↔ TypePath gs x c := by
  refine ⟨?_,fun path => path.entails⟩
  intro ent
  apply Classical.byContradiction
  intro absent
  apply nonentailment pair tag r multiple (separates h) _ ent
  have off : emptyClass gs x c = true := by
    cases e : emptyClass gs x c with
    | false => exact (absent (universal.mp e)).elim
    | true => rfl
  simp only [rejects,hx,hc,free,off,Bool.not_false,Bool.and_self]

#print axioms separates
#print axioms Hierarchy.models
#print axioms Hierarchy.entails_iff
end L4Factoidal.OWL.RdfBased.ImportFragment
