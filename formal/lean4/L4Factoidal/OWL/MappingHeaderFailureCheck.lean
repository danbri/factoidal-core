/-
Finite diagnostics for failed OWL 2 header matching. Only a positive
finding rules out a derivation. A reader refusing an unrelated triple
does not supply this evidence. See MappingHeaderFailure for the laws.
-/
import L4Factoidal.OWL.MappingHeaderFailure
import L4Factoidal.OWL.MappingHeaderCheck
import L4Factoidal.OWL.MappingPresentation
import L4Factoidal.RDF.FiniteGraph

namespace L4Factoidal.OWL.Mapping.HeaderFailureCheck
open L4Factoidal.RDF

abbrev Fetch := WfIri → Option FiniteGraph

def den (fetch : Fetch) (i : WfIri) : Option GraphDen :=
  (fetch i).map FiniteGraph.denote

private def triples := FiniteGraph.lift Presentation.canonical Presentation.congr

private theorem denotes (g : FiniteGraph) : GraphDen.ofList (triples g) = g.denote := by
  induction g using FiniteGraph.induction with
  | each xs => exact Presentation.den xs

-- Boolean tests can use the supplied enumeration directly. Only the
-- choice between several blocking imports needs a canonical order.
private def graphTest (p : GraphDen → Prop) (f : List Triple → Bool)
    (ok : ∀ xs, f xs = true ↔ p (.ofList xs)) : FiniteGraph → Bool :=
  FiniteGraph.lift f (by
    intro xs ys same
    rw [Bool.eq_iff_iff, ok, ok, same])

private theorem graphTest_iff (p f ok) (g : FiniteGraph) :
    graphTest p f ok g = true ↔ p g.denote := by
  induction g using FiniteGraph.induction with
  | each xs => exact ok xs

private def absent (xs : List Triple) : Bool :=
  !xs.any fun t => decide (t.p = rdfType ∧ t.o = .iri owlOntology)

private theorem absent_iff (xs : List Triple) :
    absent xs = true ↔ Include.Headerless (.ofList xs) := by
  simp only [absent, Bool.not_eq_true', ← Bool.not_eq_true,
    List.any_eq_true, decide_eq_true_eq, Include.Headerless, GraphDen.mem_ofList]
  constructor
  · exact fun no x mem => no ⟨⟨x, rdfType, .iri owlOntology⟩, mem, rfl, rfl⟩
  · rintro no ⟨⟨x,p,o⟩, mem, rfl, rfl⟩
    exact no x mem

/-- Absence of the type triple, independently of uniqueness. -/
def headerless := graphTest Include.Headerless absent absent_iff

theorem headerless_iff (g : FiniteGraph) :
    headerless g = true ↔ Include.Headerless g.denote :=
  graphTest_iff _ _ _ g

private def canMerge (fetch : Fetch) (xs : List Triple) : Triple → Bool
  | ⟨x,p,.iri i⟩ => decide (p = owlImports ∧ (⟨x,rdfType,.iri owlOntology⟩ : Triple) ∈ xs)
      && (fetch i).any headerless
  | _ => false

private def stable (fetch : Fetch) (xs : List Triple) : Bool :=
  !xs.any (canMerge fetch xs)

private theorem stable_iff (fetch : Fetch) (xs : List Triple) :
    stable fetch xs = true ↔ Include.NoMerges (den fetch) (.ofList xs) := by
  simp only [stable, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
  constructor
  · intro no x i doc pair read absent
    obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp read
    refine no ⟨⟨x,owlImports,.iri i⟩, pair.2, ?_⟩
    simp only [canMerge, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true]
    exact ⟨⟨True.intro,pair.1⟩,d,found,(headerless_iff d).mpr absent⟩
  · rintro stable ⟨⟨x,p,o⟩, mem, yes⟩
    cases o <;> simp only [canMerge, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Option.any_eq_true] at yes
    rename_i i
    obtain ⟨⟨rfl,typed⟩,d,found,absent⟩ := yes
    exact stable x i d.denote ⟨typed,mem⟩ (by simp [den,found]) ((headerless_iff d).mp absent)

/-- Check every requesting ontology node, including candidates that
Table 4 could exclude. This precedes header selection. -/
def noMerges (fetch : Fetch) :=
  graphTest (Include.NoMerges (den fetch)) (stable fetch) (stable_iff fetch)

theorem noMerges_iff (fetch : Fetch) (g : FiniteGraph) :
    noMerges fetch g = true ↔ Include.NoMerges (den fetch) g.denote :=
  graphTest_iff _ _ _ g

private theorem unique {g : FiniteGraph} {r : HeaderResult}
    (ok : extractHeader (triples g) = some r) : Header.Unique g.denote r.header := by
  rw [← denotes g]
  exact (extractHeader_iff ..).mp ⟨r,ok,rfl⟩

private theorem missing_iff (xs : List Triple) :
    (extractHeader xs).isNone = true ↔ Header.Failure (.ofList xs) := by
  cases he : extractHeader xs with
  | some r =>
    exact iff_of_false Bool.false_ne_true fun no =>
      no ⟨r.header, (extractHeader_iff ..).mp ⟨r,he,rfl⟩⟩
  | none =>
    refine iff_of_true rfl ?_
    rintro ⟨h,ok⟩
    obtain ⟨r,found,_⟩ := (extractHeader_iff ..).mpr ok
    rw [he] at found
    contradiction

/-- An unchanged graph with no unique Table 4 match. Use extractHeader,
since checkedHeader tests additional conditions on the residual graph. -/
def blocked (fetch : Fetch) (g : FiniteGraph) : Bool :=
  noMerges fetch g && graphTest Header.Failure (fun xs => (extractHeader xs).isNone) missing_iff g

theorem blocked_iff (fetch : Fetch) (g : FiniteGraph) :
    blocked fetch g = true ↔ Include.NoMerges (den fetch) g.denote ∧ Header.Failure g.denote := by
  rw [blocked, Bool.and_eq_true, noMerges_iff, graphTest_iff]

variable {fetch : Fetch} {g : FiniteGraph} {imported : Declarations} {o : StructuralOntology}
    {Id : Type} {F : Index Id} {start : WfIri} {root : Id}

theorem blocked_no_maps (hit : blocked fetch g = true) :
    ¬ Maps (den fetch) g.denote imported o := by
  obtain ⟨fixed,failure⟩ := (blocked_iff ..).mp hit
  exact failure.no_maps fixed

theorem blocked_no_analysis (hit : blocked fetch g = true) (source : F.raw root = g.denote) :
    ¬ F.Analyzed (den fetch) start root := by
  obtain ⟨fixed,failure⟩ := (blocked_iff ..).mp hit
  rw [← source] at fixed failure
  exact failure.no_analysis fixed

/-- Inspect only the direct imports named by the matched root header. -/
def blockedImport (fetch : Fetch) (g : FiniteGraph) : Option WfIri :=
  if noMerges fetch g then
    (extractHeader (triples g)).bind fun h =>
      h.imports.find? fun i => (fetch i).any (blocked fetch)
  else none

theorem blockedImport_no_analysis {i : WfIri} (hit : blockedImport fetch g = some i)
    (source : F.raw root = g.denote) : ¬ F.Analyzed (den fetch) start root := by
  unfold blockedImport at hit
  split at hit
  · rename_i fixed
    obtain ⟨r,ok,found⟩ := Option.bind_eq_some_iff.mp hit
    have used : r.header.imports i := List.mem_of_find?_eq_some found
    have witness := List.find?_some found
    simp only [Option.any_eq_true] at witness
    obtain ⟨d,read,bad⟩ := witness
    obtain ⟨stable,failure⟩ := (blocked_iff ..).mp bad
    have rootFixed := (noMerges_iff ..).mp fixed
    have matchRoot := unique ok
    rw [← source] at rootFixed matchRoot
    exact failure.no_analysis_import stable rootFixed matchRoot used (by simp [den,read])
  · contradiction

#print axioms headerless_iff
#print axioms noMerges_iff
#print axioms blocked_iff
#print axioms blocked_no_maps
#print axioms blocked_no_analysis
#print axioms blockedImport_no_analysis

end L4Factoidal.OWL.Mapping.HeaderFailureCheck
