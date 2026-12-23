/-
OWL 2 Structural Specification §§3.4, 5.8.1 and 11.2.
End-to-end checks on written and resolved sources, including a
cycle below the root and two imports with a common target.
-/
import L4Factoidal.OWL.FamilySyntaxCheck

namespace L4Factoidal.OWL.FamilySyntaxCheck.Tests
open Struct Struct.DL Mapping Mapping.Resolve L4Factoidal.RDF

private def a : WfIri := ⟨"urn:doc:root",rfl⟩
private def b : WfIri := ⟨"urn:doc:child",rfl⟩
private def c : WfIri := ⟨"urn:doc:other",rfl⟩
private def aliasB : WfIri := ⟨"urn:access:child",rfl⟩
private def parentClass : WfIri := ⟨"urn:cls:parent",rfl⟩
private def childClass : WfIri := ⟨"urn:cls:child",rfl⟩
private def pass : Report := ⟨true,true,true,true,true,true,true,true,true,true,true,true,true⟩

-- A standalone reading is unavailable for an unresolved import.
#guard standalone { imports := [b] } == none
#guard standalone {} == some pass
#guard standalone { iri := some a, versionIri := some b } == some pass
#guard standalone { versionIri := some b } == some { pass with headers := false }
#guard standalone { axioms := [.declaration [] .namedIndividual DS.thing] } ==
  some { pass with entities := false }
#guard standalone { axioms := [.equivalentClasses [] [.cls DS.thing,.cls DS.thing]] } ==
  some { pass with arity := false }
#guard standalone { axioms := [.declaration [] .dataProperty DS.topData] } ==
  some { pass with topData := false }

-- An importer cannot provide a missing definition to its child.
private def source (child : Bool) : Ontology :=
  if child then { iri := some b, axioms := [.declaration [] .datatype c] }
  else { iri := some a, imports := [b], axioms := [.datatypeDefinition [] c (.datatype xsdString)] }

private def unionDoc : Ontology :=
  { axioms := (source false).axioms ++ (source true).axioms }

#guard standalone unionDoc == some pass
#guard review false [false,true] List.mem_cons_self source
  (fun child _ => if child then source true else unionDoc) == { pass with definitions := false }

private def header (i : WfIri) := typeTriple (.iri i) owlOntology
private def link (owner access : WfIri) : Triple := ⟨.iri owner,owlImports,.iri access⟩

private def cycle : Retrieval where
  resolve i := some (if i = aliasB then b else i)
  load i :=
    let rows := [(a,[header a,link a b,link a aliasB,typeTriple (.iri parentClass) owlClass]),
                 (b,[header b,link b c]), (c,[header c,link c aliasB,typeTriple (.iri childClass) owlClass])]
    (rows.lookup i).map FiniteGraph.ofList

#guard match read cycle ⟨3,2⟩ a with
  | .ok out =>
    if h : b ∈ out.keys then
      let keys := out.fromKey b h
      let closure := out.closureAt b h
      out.keys.length == 3 && keys.length == 2 && keys.contains b && keys.contains c &&
        !(keys.contains a) && out.logical.axioms.length == 2 &&
        closure.axioms.length == 1 && out.syntaxReport == pass
    else false
  | .error _ => false

/-- A failed field precludes the full structural conditions even if
the caller supplies a different datatype map. -/
theorem rejected {V : Type} (D : DS.DatatypeMap V) {doc : Ontology} {r : Report}
    (hit : standalone doc = some r) (bad : r.mandatory = false) :
    ¬ (single doc).Conditions D () := by
  intro h
  have yes := ((standalone_conditions hit D).mp h).1
  simp [bad] at yes

/-- Reversing or repeating the family presentation has no effect. -/
theorem presentation {r : Retrieval} {i : WfIri} (out : Result r i) :
    ∃ mem : out.root ∈ out.keys.reverse ++ out.keys,
      review out.root (out.keys.reverse ++ out.keys) mem out.docs
        (fun k h => out.closureAt k (by simpa using h)) = out.syntaxReport := by
  have reach : ∀ k, k ∈ out.keys.reverse ++ out.keys ↔
      Imports.Closure out.family.edge out.root k := fun k => by simp [out.keys_iff]
  refine ⟨(reach _).mpr .self,Report.Spec.unique ?_ out.syntaxReport_spec⟩
  exact review_spec reach (fun _ _ => rfl) (fun _ h => out.closureAt_ids (by simpa using h))

#print axioms rejected
#print axioms presentation
end L4Factoidal.OWL.FamilySyntaxCheck.Tests
