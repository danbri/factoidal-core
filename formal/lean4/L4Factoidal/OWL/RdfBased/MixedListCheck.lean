/-
A sufficient assignment check for OWL 2 RDF-Based Semantics (2012),
Tables 5.4 and 5.9. The proposed list reads [owl:Thing, owl:Nothing].
Its head can share a resource with rdfs:Datatype. Its tail can share
one with owl:TransitiveProperty. These choices belong to a particular
interpretation and impose no restrictions on other models.
-/
import L4Factoidal.OWL.RdfBased.ClassListCheck

namespace L4Factoidal.OWL.RdfBased.MixedListCheck
open L4Factoidal.RDF RL
open VocabularyTables (owlDisjointUnionOf)
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)

def mixed : List Triple :=
  [⟨.iri RDFS.rdfsDatatype,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri RDFS.rdfsDatatype,rdfFirst,.iri owlThing⟩,
   ⟨.iri RDFS.rdfsDatatype,rdfRest,.iri owlTransitiveProperty⟩,
   ⟨.iri owlThing,owlUnionOf,.iri RDFS.rdfsDatatype⟩,
   ⟨.iri owlNothing,owlIntersectionOf,.iri RDFS.rdfsDatatype⟩,
   ⟨.iri owlThing,owlDisjointUnionOf,.iri RDFS.rdfsDatatype⟩,
   ⟨.iri owlThing,owlComplementOf,.iri owlNothing⟩]

def facts : List Triple := mixed ++ ClassListCheck.basic ++ ClassListCheck.singleton

private def lastCell (xs : List Triple) (x : Term) : Bool :=
  xs.any fun t => t.s.toTerm == x && t.p == rdfRest && t.o == .iri rdfNil

private def lastValue (xs : List Triple) (x : Term) : Bool :=
  xs.any fun t => t.o == x && t.p == rdfFirst && lastCell xs t.s.toTerm

/-- Try the empty class for an intersection or the
last entry of a list. Its complement is the universal class.
Shared cells and repeated names are assigned
once, including when a class is also used as a list element. -/
private def alias (xs : List Triple) (x : Term) : WfIri :=
  if lastCell xs x then owlTransitiveProperty
  else if xs.any fun t => t.s.toTerm == x && t.p == rdfRest then RDFS.rdfsDatatype
  else if lastValue xs x || xs.any fun t => t.s.toTerm == x &&
      (t.p == owlIntersectionOf || (t.p == owlComplementOf && !lastValue xs t.o)) then owlNothing
  else owlThing

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

/-- Look for a nonterminal list cell and verify every asserted triple
under the candidate assignment, including all protected vocabulary. -/
def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == rdfRest && t.o != .iri rdfNil) &&
    resourceOnly xs && xs.all AliasInput.names &&
    (let chosen := plan xs
     xs.all fun t => decide (ground chosen t ∈ facts))

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have last : lastCell xs = lastCell ys := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [lastCell,List.any_eq_true,same]
  have value : lastValue xs = lastValue ys := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [lastValue,last,List.any_eq_true,same]
  have assign : alias xs = alias ys := by
    funext x
    simp only [alias,last,value,Bool.or_eq_true,List.any_eq_true,same]
  simp only [plan,assign]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Legacy.resource_congr same,plan_congr same,same]

theorem resource (ok : check xs = true) : resourceOnly xs = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.2

theorem names (ok : check xs = true) : xs.all AliasInput.names = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.2

theorem holds {i : RDF.Interp}
    (sound : GraphDen.HoldsAll i (blanks i (plan xs)) (.ofList facts))
    (ok : check xs = true) :
    GraphDen.HoldsAll (Rename.rename i (plan xs).change) (blanks i (plan xs)) (.ofList xs) :=
  AliasSearch.holdsOfFacts (resource ok) sound (Bool.and_eq_true_iff.mp ok).2

#print axioms plan_congr
#print axioms check_congr
#print axioms holds
end L4Factoidal.OWL.RdfBased.MixedListCheck
