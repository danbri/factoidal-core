/-
OWL 2 Mapping to RDF Graphs §3, Structural Specification §3.6 and
Direct Semantics §§2.4–2.5, second edition. Connect either reading
of Table 5 on a standalone graph to CP 1–6 for the very same source
and axiom set used by the structural checker. The caller supplies
the RDF/XML judgement, retrieval and resolution of the document.
-/
import L4Factoidal.OWL.CheckedStructure
import L4Factoidal.OWL.MappingFirstCheck
import L4Factoidal.OWL.MappingFirstTasks

namespace L4Factoidal.OWL.CheckedStructure.Source
open L4Factoidal.RDF Struct Mapping RdfBased.JointDatatypes

variable {r : FirstReading} {xs : List Triple} {d : Ontology}

/-- Reader invariant.
Says: The base reader rejects any triple with the imports predicate.
Does not say: An OWL 2 DL document must be standalone. -/
private theorem base_no_imports (mapped : Checked.read xs = some d) :
    ∀ t ∈ GraphDen.ofList xs, t.p ≠ owlImports := by
  let g := Presentation.canonical xs
  change (if NamedCheck.standalone g then
    (prepare g []).bind (Checked.finish · []) else none) = some d at mapped
  split at mapped
  · rename_i test
    rw [← Presentation.den xs]
    intro t mem
    exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp test t mem)).1
  · contradiction

/-- Reader invariant.
Says: Both standalone routes exclude imports from the original graph.
Does not say: Removing a list type can never affect a mapping. -/
theorem standalone_no_imports (mapped : FirstCheck.read r xs = some d) :
    ∀ t ∈ GraphDen.ofList xs, t.p ≠ owlImports := by
  cases r with
  | iriOrBlank => exact base_no_imports mapped
  | anyObject =>
    simp only [FirstCheck.read] at mapped
    split at mapped
    · rename_i eligible
      exact (FirstCheck.eligible_iff.mp eligible).2
    · contradiction

variable {Id : Type} {input : RdfInput Id} {root : Id}
  {s : Source} {mode : Policy} {o : Options}

/-- Composition.
Says: The original retrieved graph admits this exact standalone
source at CP 6 on the selected datatype map and Table 5 reading.
Does not say: All canonical parsings yield this source. -/
theorem standalone_admits (law : mode.Allows o) (mapped : FirstCheck.read r xs = some d)
    (built : standalone d = some s) (ok : s.accepts mode = true)
    (found : input.fetch input.start = some (.ofList xs))
    (resolved : input.resolve input.start = some root) :
    r.AdmitsSource input (direct o) d.written := by
  have valid := standalone_valid built
  have dl := conditions law ok valid
  have empty : ∀ i, ¬ d.written.imports i := by
    intro i mem
    obtain ⟨_,absurd⟩ := dl.atRoot.resolved i mem
    contradiction
  have cover := valid.cover.symm
  change (FamilySyntaxCheck.single d).axiomSet () = s.logical.written.axioms at cover
  rw [standalone_logical built] at cover
  have closure := dl.atRoot.closure
  rw [DL.Family.identities,cover] at closure
  refine FirstReading.admitsSource_of_reads ?_ empty dl.names dl.atRoot.source closure
  have absent := standalone_no_imports mapped
  rw [FirstReading.reads_no_imports r found resolved (fun _ _ mem => absent _ mem rfl)]
  have decl : ofDeclarations [] = fun _ _ => False := by
    funext k i
    simp [ofDeclarations]
  rw [← decl]
  exact FirstCheck.read_sound mapped input.fetch

/-- Composition.
Says: The accepted source supplies a Direct DL input for the original
RDF/XML document. Its complete axiom closure is the checked theory.
Does not say: Parsing bytes or finding the retrieval was verified. -/
theorem standalone_input (law : mode.Allows o) (mapped : FirstCheck.read r xs = some d)
    (built : standalone d = some s) (ok : s.accepts mode = true)
    (xml : input.xml) (found : input.fetch input.start = some (.ofList xs))
    (resolved : input.resolve input.start = some root) :
    r.DLInput input (JointScope.vocab o) s.theory := by
  have admitted := standalone_admits law mapped built ok found resolved
  rw [← standalone_logical built] at admitted
  exact admitted.input xml (scope law ok)

#print axioms standalone_no_imports
#print axioms standalone_admits
#print axioms standalone_input
end L4Factoidal.OWL.CheckedStructure.Source
