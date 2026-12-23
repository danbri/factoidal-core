/-
OWL 2 Conformance (2012), §§3.2.1–3.2.3. Read one role of one
normative form from the pinned catalogue. A second serialisation,
an alternative test or a different role cannot supply a missing input.
The RDF mapping proofs begin at the parsed graph. The Functional
Syntax proofs begin at the reader result and its prefix declarations.
-/
import Harness.OwlFamilyInputs
import L4Factoidal.OWL.CheckedSource
import L4Factoidal.OWL.FunctionalSyntax
import L4Factoidal.OWL.PrefixRefinement

namespace OwlStructuralInputs
open L4Factoidal.RDF L4Factoidal.OWL CheckedStructure Profiles.Identification

structure Document where
  source : Option Source
  «prefix» : String

private def resolve (f : OwlFamilyInputs.Family) :=
  let limit := f.documents.length + f.unavailable.length
  Mapping.Resolve.read f.retrieval ⟨limit,256⟩ f.start

/-- The standalone and import routes have the same limits and supply
of documents as the RDF/XML family review. -/
def readGraph (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case) (g : Graph) :
    Option Source :=
  if OwlFamilyInputs.importsGraph g then
    (OwlFamilyInputs.prepare imports c g).toOption.bind fun f =>
      (resolve f).toOption.map Source.resolved
  else (Mapping.Checked.read g).bind Source.standalone

variable {imports : List OwlProbe.ImportDoc} {c : OwlProbe.Case} {g : Graph} {s : Source}

/-- Extensionality.
Says: Reordering and repeating triples preserve both routes and their results.
Does not say: Distinct blank node names have been identified. -/
theorem readGraph_congr (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case)
    {xs ys : Graph} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    readGraph imports c xs = readGraph imports c ys := by
  have den : GraphDen.ofList xs = .ofList ys := GraphDen.ext same
  simp only [readGraph,OwlFamilyInputs.importsGraph_congr same,
    OwlFamilyInputs.prepare_congr imports c same,Mapping.Checked.read_congr den]

open Struct.Structural in
/-- Mapping.
Says: A standalone source witnesses a mapping of the whole parsed graph.
Does not say: The reading is unique or meets the DL conditions. -/
theorem readGraph_standalone (alone : OwlFamilyInputs.importsGraph g = false)
    (ok : readGraph imports c g = some s) (fetch : WfIri → Option GraphDen) :
    Mapping.Maps fetch (.ofList g) (Mapping.ofDeclarations [])
      (s.logical.denote axiomId annotationId) ∧
      s.reading.Valid (FamilySyntaxCheck.single s.logical) () := by
  simp only [readGraph,alone,Bool.false_eq_true,if_false] at ok
  obtain ⟨d,read,hit⟩ := Option.bind_eq_some_iff.mp ok
  rw [Source.standalone_logical hit]
  exact ⟨Mapping.Checked.read_sound read fetch,Source.standalone_valid hit⟩

/-- Resolution.
Says: A successful import route uses the family prepared from this root
and the linked wrappers, with the full axiom closure at the root.
Does not say: Every available wrapper contributes axioms. -/
theorem readGraph_imports (needed : OwlFamilyInputs.importsGraph g = true)
    (ok : readGraph imports c g = some s) :
    ∃ (f : OwlFamilyInputs.Family) (out : Mapping.Resolve.Result f.retrieval f.start),
      OwlFamilyInputs.prepare imports c g = .ok f ∧
      s.reading.Valid out.family out.root ∧
      s.logical.written.axioms = out.family.axiomSet out.root := by
  simp only [readGraph,needed,if_true] at ok
  obtain ⟨f,prepared,hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨f,out,?_,Source.resolved_valid out,out.logical_eq⟩
  cases h : OwlFamilyInputs.prepare imports c g <;> rw [h] at prepared
  · contradiction
  · exact congrArg Except.ok (Option.some.inj prepared)

private def header (text : String) : String :=
  if FS.Prefix.diagnose text .strict = some true then "strict"
  else if FS.Prefix.diagnose text .tolerant = some true then "tolerant"
  else "invalid"

/-- Preserve the header diagnostic even if the body cannot be read.
The caller can require strict declarations or accept coherent repetition. -/
def readFunctional (text : String) : Document :=
  let label := header text
  ⟨if label = "invalid" then none else (FS.parseOntology text).bind Source.standalone,label⟩

/-- Representation.
Says: A successful reading uses the parsed ontology without pending
imports. The recorded policy determines the declaration conditions.
Does not say: The reader checks every grammar production. -/
theorem readFunctional_spec {text : String} (ok : (readFunctional text).source = some s) :
    FS.parseOntology text = some s.logical ∧ s.logical.imports = [] ∧
    ∃ ds, FS.Prefix.extract text = some ds ∧
      FS.Prefix.Accepts (fun i => isAbsoluteIri i = true) .tolerant ds ∧
      ((readFunctional text).prefix = "strict" ↔
        FS.Prefix.Valid (fun i => isAbsoluteIri i = true) ds) := by
  simp only [readFunctional] at ok ⊢
  split at ok
  · contradiction
  rename_i valid
  obtain ⟨d,parsed,hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,info,_⟩ := Option.map_eq_some_iff.mp (Source.standalone_reading hit)
  rw [Source.standalone_logical hit]
  refine ⟨parsed,(FamilySyntaxCheck.standalone_spec info).1,?_⟩
  unfold header at valid ⊢
  split
  · rename_i strict
    obtain ⟨ds,ex,decls⟩ := (FS.Prefix.diagnose_strict_iff text).mp strict
    exact ⟨ds,ex,FS.Prefix.accepts_tolerant decls,iff_of_true rfl decls⟩
  · rename_i strict
    rw [if_neg strict] at valid
    split at valid
    · rename_i tolerant
      obtain ⟨ds,ex,decls⟩ := (FS.Prefix.diagnose_iff text .tolerant).mp tolerant
      rw [if_pos tolerant]
      exact ⟨ds,ex,decls,iff_of_false (by decide)
        (fun h => strict ((FS.Prefix.diagnose_strict_eq ex).mpr h))⟩
    · exact (valid rfl).elim

def load (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case) (form : String)
    (purpose : Purpose) : Document :=
  match form with
  | "FUNCTIONAL" =>
    let text := match purpose with
      | .input => none
      | .premise => c.fsPremiseText
      | .conclusion => c.fsConclusionText
      | .nonConclusion => c.fsNonConclusionText
    if c.normSyntax.contains form then
      (text.map readFunctional).getD ⟨none,"invalid"⟩
    else ⟨none,"invalid"⟩
  | "RDFXML" =>
    let (role,text) := match purpose with
      | .input => ("input",c.inputOntology)
      | .premise => ("premise",c.premise)
      | .conclusion => ("conclusion",c.conclusion)
      | .nonConclusion => ("nonConclusion",c.nonConclusion)
    let source := do
      guard (c.normSyntax.contains form)
      let input ← text
      let graph ← (OwlProbe.parseDoc role c.iri input).toOption
      readGraph imports c graph
    ⟨source,"n/a"⟩
  | _ => ⟨none,"n/a"⟩

-- Different headers on different roles of a single test. Neither the
-- premise nor the conclusion can be reused as the missing non-conclusion.
private def sample : OwlProbe.Case where
  normSyntax := ["FUNCTIONAL","RDFXML"]
  fsPremiseText := some "Ontology()"
  fsConclusionText := some "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology()"

#guard (load [] sample "FUNCTIONAL" .premise).prefix == "strict"
#guard (load [] sample "FUNCTIONAL" .premise).source.isSome
#guard (load [] sample "FUNCTIONAL" .conclusion).prefix == "tolerant"
#guard (load [] sample "FUNCTIONAL" .conclusion).source.isSome
#guard (load [] sample "FUNCTIONAL" .nonConclusion).source.isNone
#guard (load [] sample "RDFXML" .premise).source.isNone
#guard (load [] { sample with normSyntax := ["RDFXML"] } "FUNCTIONAL" .premise).source.isNone
#guard (readFunctional "Prefix(xsd:=<urn:wrong>) Ontology()").source.isNone
#guard (readFunctional "Ontology(Import(<urn:unresolved>))").source.isNone

#print axioms readGraph_congr
#print axioms readGraph_standalone
#print axioms readGraph_imports
#print axioms readFunctional_spec

end OwlStructuralInputs
