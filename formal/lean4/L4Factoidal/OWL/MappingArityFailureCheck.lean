/-
Finite decision for the sufficient graph condition in MappingArityFailure.
The graph is extensional. Sequence order matters within an RDF collection
but order and repetition of the graph's triples are immaterial.
-/
import L4Factoidal.OWL.MappingArityFailure
import L4Factoidal.OWL.MappingRepeatedIntersectionCheck
import L4Factoidal.OWL.MappingFirstFamilyCheck

namespace L4Factoidal.OWL.Mapping.ArityFailureCheck
open L4Factoidal.RDF Struct ArityFailure EquivalenceEdge

private def candidate (xs : List Triple) : Triple → Bool
  | ⟨x,p,.bnode b⟩ => p == owlEquivalentClass &&
      (x == .bnode b || RepeatedIntersectionCheck.check xs b)
  | _ => false

private theorem candidate_iff (xs : List Triple) :
    xs.any (candidate xs) = true ↔
      ∃ x b, edge x b ∈ GraphDen.ofList xs ∧ Repeated (.ofList xs) x b := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨s,p,o⟩,mem,hit⟩
    cases o <;> try contradiction
    simp only [candidate,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,
      RepeatedIntersectionCheck.check_iff] at hit
    obtain ⟨rfl,rep⟩ := hit
    exact ⟨s,_,mem,rep⟩
  · rintro ⟨s,b,mem,rep⟩
    refine ⟨edge s b,mem,?_⟩
    simpa only [edge,candidate,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,
      RepeatedIntersectionCheck.check_iff,true_and,Repeated] using rep

private def noImports (xs : List Triple) : Bool :=
  xs.all fun t => match t.o with
    | .iri _ => t.p != owlImports
    | _ => true

private theorem noImports_iff (xs : List Triple) :
    noImports xs = true ↔ ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ GraphDen.ofList xs := by
  rw [noImports,List.all_eq_true]
  constructor
  · intro ok x i mem
    have := ok ⟨x,owlImports,.iri i⟩ mem
    simp at this
  · rintro no ⟨s,p,o⟩ mem
    cases o <;> try rfl
    apply bne_iff_ne.mpr
    intro eq
    change p = owlImports at eq
    subst p
    exact no s _ mem

/-- A miss means that this particular obstruction was not established. -/
def check (xs : List Triple) : Bool :=
  xs.any (candidate xs) && noImports xs && FirstCheck.noType xs &&
    (let upper := table6List xs
     !allDecl upper [] .annotationProperty owlEquivalentClass &&
     !allDecl upper [] .objectProperty owlEquivalentClass)

/-- Reflection.
Says: the tests on the presentation recognise precisely the sufficient
condition on the underlying graph.
Does not say: the condition covers every arity violation. -/
theorem check_iff (xs : List Triple) : check xs = true ↔ Failure (.ofList xs) := by
  have empty : ofDeclarations [] = fun _ _ => False := by
    funext k i
    simp [ofDeclarations]
  simp only [check,Bool.and_eq_true,candidate_iff,noImports_iff,FirstCheck.noType_iff,
    Bool.not_eq_true',← Bool.not_eq_true,allDecl_iff,table6List_eq,empty]
  exact ⟨fun ⟨⟨⟨w,n⟩,l⟩,a,p⟩ => ⟨n,l,a,p,w⟩,
    fun h => ⟨⟨⟨h.witness,h.noImports⟩,h.lists⟩,h.annotation,h.property⟩⟩

theorem check_congr {xs ys : List Triple} (same : GraphDen.ofList xs = .ofList ys) :
    check xs = check ys := by
  rw [Bool.eq_iff_iff,check_iff,check_iff,same]

def checkGraph := FiniteGraph.lift check check_congr

theorem checkGraph_iff (g : FiniteGraph) : checkGraph g = true ↔ Failure g.denote := by
  induction g using FiniteGraph.induction with
  | each xs => exact check_iff xs

#print axioms check_iff
#print axioms check_congr
#print axioms checkGraph_iff
end L4Factoidal.OWL.Mapping.ArityFailureCheck
