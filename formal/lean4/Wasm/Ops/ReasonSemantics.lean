/-
RDF 1.2 Semantics §9. Check the RDFS operation against the independent
model conditions at the graph boundary. Kept with the dispatch tests
so the proof dependencies are separate from the compiled operations.
-/
import Wasm.Ops.Reason
import Wasm.Ops.QueryExtras
import Wasm.Ops.Explain
import L4Factoidal.RDF.Spec12Closure

namespace L4Wasm.Ops
open L4Factoidal.RDF L4Factoidal.RDFS

private theorem rdfs_run (K : List WfIri) (g : Graph) :
    (L4Factoidal.Dataflow.rdfsReasoner K).run g =
      Regime.rdfs.closure K (cmpSlice g) g := by
  simp only [L4Factoidal.Dataflow.rdfsReasoner, L4Factoidal.Dataflow.cmpSlice, Regime.closure]

/-- The closure uses exactly the names that every RDF 1.2 interpretation
is required to recognise. Larger datatype maps are allowed in the model. -/
theorem rdfs_run_sound (M : Spec12.DatatypeMap) (g : Graph) :
    Spec12.EntailsUnder M Spec12.Rdfs (.ofList g)
      (.ofList ((L4Factoidal.Dataflow.rdfsReasoner (Edition.datatypes .v12 .rdfs [])).run g)) := by
  rw [rdfs_run]
  intro i hi hg
  have known : ∀ d ∈ Edition.datatypes .v12 .rdfs [], M.recognises d := by
    change ∀ d ∈ [xsdString, rdfLangString, rdfDirLangString], M.recognises d
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl)
    · exact hi.string
    · exact hi.lang
    · exact hi.dirLang
  exact Spec12.rdfsClosure_sound known g g i hi hg

theorem closureStreamOf_rdfs_spec12 (M : Spec12.DatatypeMap) (ds : Dataset) (hs : ds.IsSet)
    (safe : roundTripSafe .rdf12 ds = true) (g : Graph)
    (result : closureStreamOf ds "rdfs" = .ok g) :
    Spec12.EntailsUnder M Spec12.Rdfs (.ofList ds.default) (.ofList g) := by
  rw [closureStreamOf_rdfs_safe_output ds hs safe g result]
  exact rdfs_run_sound M ds.default

theorem closeDefaultGraph_rdfs_spec12 (M : Spec12.DatatypeMap) (ds out : Dataset)
    (result : closeDefaultGraph "RDFS" ds = .ok out) :
    out.named = ds.named ∧
    Spec12.EntailsUnder M Spec12.Rdfs (.ofList ds.default) (.ofList out.default) := by
  simp only [closeDefaultGraph, Except.ok.injEq] at result
  have sound := rdfs_run_sound M ds.default
  generalize L4Factoidal.Dataflow.rdfsReasoner (Edition.datatypes .v12 .rdfs []) = r
    at result sound
  subst out
  exact ⟨rfl, sound⟩

#print axioms closureStreamOf_rdfs_spec12
#print axioms closeDefaultGraph_rdfs_spec12

namespace DTests
private def row := iriTriple rdfDirLangString rdfType rdfsDatatype
private def goal :=
  "<" ++ rdfDirLangString.val ++ "> <" ++ rdfType.val ++ "> <" ++ rdfsDatatype.val ++ "> ."
#guard (owlClosure "" "RDFS").contains goal
#guard ((closeDefaultGraph "RDFS" Dataset.empty).toOption.map (·.default.mem row)) == some true
#guard (explainGraph "" goal).contains "\"entailed\":true"
open L4Factoidal.JSON in
private def ask (mode : String) : Option Bool := do
  let envelope ← (parseJson (queryRawParsed Dataset.empty ("ASK { " ++ goal ++ " }")
    mode "json")).toOption
  let .string text ← envelope.field? "text" | none
  let result ← (parseJson text).toOption
  let .bool b ← result.field? "boolean" | none
  return b

#guard ask "RDFS" == some true
#guard ask "none" == some false

end DTests
end L4Wasm.Ops
