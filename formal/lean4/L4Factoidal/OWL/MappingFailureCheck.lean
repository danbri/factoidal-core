/-
A sufficient test for failure of OWL 2 canonical parsing. The root
and all direct imports come from the same finite graph retrieval.
These tests use MappingSpec's IRI-or-blank reading of Table 5.
The absence of a finding leaves both parsing and DL membership open.

OWL 2 Mapping to RDF Graphs §3 and Structural Specification §3.6.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
-/
import L4Factoidal.OWL.MappingInputFailure
import L4Factoidal.OWL.MappingHeaderFailureCheck
import L4Factoidal.OWL.MappingAssignmentFailureCheck
import L4Factoidal.OWL.MappingSimpleBodyCheck
import L4Factoidal.OWL.MappingListFailureCheck
import L4Factoidal.OWL.MappingListTypeFailureCheck
import L4Factoidal.OWL.MappingClassFailureCheck
import L4Factoidal.OWL.MappingInverseFailureCheck

namespace L4Factoidal.OWL.Mapping.FailureCheck
open L4Factoidal.RDF HeaderFailureCheck

inductive Reason where
  | missingHeader
  | ambiguousHeader
  | importHeader (target : WfIri)
  | assignment
  | blankNode
  | listNoSequence
  | list
  | classAssignment
  | anonymousPropertyType
  deriving BEq, Repr, DecidableEq

private def hasImports (xs : List Triple) : Bool :=
  xs.any fun t => t.p == owlImports

private theorem imports_congr {xs ys : List Triple} (eq : GraphDen.ofList xs = .ofList ys) :
    hasImports xs = hasImports ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasImports,List.any_eq_true,GraphDen.ofList_eq_iff.mp eq]

/-- A missing list reading gives an additional diagnosis only when
a separate check proves that a triple cannot be consumed. -/
private def body (xs : List Triple) : Option Reason :=
  if AssignmentFailureCheck.check xs then some .assignment
  else if SimpleBodyCheck.check xs then some .blankNode
  else if ListTypeFailureCheck.check xs then
    some (if ListFailure.checkAny xs then .listNoSequence else .list)
  else if ClassFailureCheck.check xs then some .classAssignment
  else if InverseFailureCheck.check xs then some .anonymousPropertyType
  else none

private theorem body_congr {xs ys : List Triple} (eq : GraphDen.ofList xs = .ofList ys) :
    body xs = body ys := by
  rw [body,body,AssignmentFailureCheck.check_congr eq,SimpleBodyCheck.check_congr eq,
    ListTypeFailureCheck.check_congr eq,ListFailure.checkAny_congr eq,
    ClassFailureCheck.check_congr eq,InverseFailureCheck.check_congr eq]

/-- With any owl:imports predicate, inspect only header obstructions.
When several direct imports are blocked the choice is canonical. -/
def find (fetch : Fetch) (start : WfIri) : Option Reason :=
  match fetch start with
  | none => none
  | some g =>
    if blocked fetch g then
      some (if headerless g then .missingHeader else .ambiguousHeader)
    else if FiniteGraph.lift hasImports imports_congr g then
      (blockedImport fetch g).map .importHeader
    else FiniteGraph.lift body body_congr g

/-- The entire result, including any imported IRI, depends only on
the graph at each retrieval, in its own blank-node scope. -/
theorem find_congr {f k : Fetch} (same : den f = den k) (start : WfIri) :
    find f start = find k start := by
  have eq : f = k := by
    funext i
    have atIri := congrFun same i
    cases a : f i <;> cases b : k i <;> simp [den,a,b] at atIri ⊢
    exact FiniteGraph.ext atIri
  rw [eq]

variable {Id : Type} {d : RdfInput Id} {fetch : Fetch} {why : Reason}

private theorem body_sound {g : FiniteGraph} (read : d.fetch d.start = some g.denote)
    (hit : FiniteGraph.lift body body_congr g = some why) : d.PopulationFailure := by
  induction g using FiniteGraph.induction with
  | each xs =>
    change body xs = some why at hit
    unfold body at hit
    split at hit
    · rename_i blocked
      obtain ⟨absent,bad⟩ := (AssignmentFailureCheck.check_iff xs).mp blocked
      exact RdfInput.PopulationFailure.of_assignment read absent bad
    split at hit
    · rename_i blocked
      obtain ⟨absent,bad⟩ := (SimpleBodyCheck.check_iff xs).mp blocked
      have empty : ofDeclarations [] = fun _ _ => False := by
        funext k i
        simp [ofDeclarations]
      rw [empty] at bad
      exact RdfInput.PopulationFailure.of_simple_body read
        (fun x i h => absent ⟨x,owlImports,.iri i⟩ h rfl) bad
    split at hit
    · rename_i blocked
      obtain ⟨absent,bad⟩ := (ListTypeFailureCheck.check_iff xs).mp blocked
      exact RdfInput.PopulationFailure.of_list_type read absent bad
    split at hit
    · exact ClassFailureCheck.sound read (by assumption)
    split at hit
    · exact InverseFailureCheck.sound read (by assumption)
    contradiction

/-- Every positive finding excludes all populations compatible with
the given retrieval. This implication needs no parser completeness
claim and does not infer an answer to a semantic test. -/
theorem sound (source : d.fetch = den fetch) (hit : find fetch d.start = some why) :
    d.PopulationFailure := by
  unfold find at hit
  cases root : fetch d.start with
  | none => simp [root] at hit
  | some g =>
    have read : d.fetch d.start = some g.denote := by simp [source,den,root]
    simp only [root] at hit
    split at hit
    · rename_i bad
      apply RdfInput.PopulationFailure.of_maps read
      rw [source]
      exact fun _ _ => blocked_no_maps bad
    split at hit
    · obtain ⟨i,bad,_⟩ := Option.map_eq_some_iff.mp hit
      apply RdfInput.PopulationFailure.of_analysis read
      rw [source]
      exact fun _ _ eq => blockedImport_no_analysis bad eq
    exact body_sound read hit

#print axioms find_congr
#print axioms sound
end L4Factoidal.OWL.Mapping.FailureCheck
