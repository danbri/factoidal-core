/-
Finite assignment client for OWL 2 RDF-Based Semantics (2012),
Tables 5.4, 5.6 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Propose one interpretation of the graph names and blank nodes.
The complete set of ground facts must hold in the same interpretation.
Constructing that interpretation is a separate obligation.
-/
import L4Factoidal.OWL.RdfBased.ClassListCheck
import L4Factoidal.OWL.RdfBased.RestrictionModelCheck

namespace L4Factoidal.OWL.RdfBased.LinkedListCheck
open L4Factoidal.RDF RL
open VocabularyTables (owlTopObjectProperty)
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)

def facts : List Triple := ClassListCheck.facts ++ RestrictionModelCheck.facts

private def cellEdge (t : Triple) : Bool := t.p == rdfFirst || t.p == rdfRest

private def choose (cell property : WfIri) : WfIri :=
  if property == owlTopObjectProperty then property else cell

/-- Use just the collection links to choose cells. This prevents an unrelated
restriction triple from triggering the empty-class fallback for a singleton.
A target of owl:onProperty gets one property alias everywhere it occurs. -/
def plan (xs : List Triple) : Plan :=
  let cells := ClassListCheck.plan (xs.filter cellEdge)
  let roles := RestrictionModelCheck.plan xs
  ⟨fun u => choose (cells.names u) (roles.names u),
   fun b => choose (cells.blanks b) (roles.blanks b)⟩

/-- Require both a list and a restriction link. Test the whole input
against the facts, including any conflicting uses of a proposed alias. -/
def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == rdfFirst) && (xs.any fun t => t.p == owlOnProperty) &&
    resourceOnly xs && xs.all AliasInput.names &&
    (let chosen := plan xs
     xs.all fun t => decide (ground chosen t ∈ facts))

variable {xs ys : List Triple}

/-- Assignment invariance.
Says: only membership in the graph affects the plan.
Does not say: the proposed plan realises the graph. -/
theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have cells : ∀ t, t ∈ xs.filter cellEdge ↔ t ∈ ys.filter cellEdge := by
    simp only [List.mem_filter,same,implies_true]
  rw [plan,plan,ClassListCheck.plan_congr cells,RestrictionModelCheck.plan_congr same]

/-- Presentation invariance.
Says: reordering or repeating input triples preserves the check.
Does not say: changing the order encoded by rdf:rest preserves it. -/
theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Legacy.resource_congr same,plan_congr same,same]

section
variable (ok : check xs = true)
include ok

theorem hasFirst : (xs.any fun t => t.p == rdfFirst) = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1.1

theorem hasProperty : (xs.any fun t => t.p == owlOnProperty) = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1.2

theorem resource : resourceOnly xs = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.2

theorem names : xs.all AliasInput.names = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.2

theorem accepted : (xs.all fun t => decide (ground (plan xs) t ∈ facts)) = true :=
  (Bool.and_eq_true_iff.mp ok).2
end

/-- Assignment soundness.
Says: if a single interpretation satisfies the ground facts, the
renamed interpretation satisfies every checked input triple.
Does not say: the two sets of facts are independently realisable in
ways that can be combined. -/
theorem holds {i : RDF.Interp}
    (sound : GraphDen.HoldsAll i (blanks i (plan xs)) (.ofList facts))
    (ok : check xs = true) :
    GraphDen.HoldsAll (Rename.rename i (plan xs).change) (blanks i (plan xs)) (.ofList xs) :=
  AliasSearch.holdsOfFacts (resource ok) sound (accepted ok)

#print axioms plan_congr
#print axioms check_congr
#print axioms accepted
#print axioms holds
end L4Factoidal.OWL.RdfBased.LinkedListCheck
