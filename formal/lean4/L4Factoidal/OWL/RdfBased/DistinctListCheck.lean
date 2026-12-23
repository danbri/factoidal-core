/-
An OWL 2 RDF-Based Semantics (2012) Table 5.10 model search client.
One interpretation has four linked cells with different first values.
The checker tries to align a list with a suffix of those cells. The
bound and assignment choices belong to the search alone. Every triple,
including every use of a name outside the list, must pass the check.
-/
import L4Factoidal.OWL.RdfBased.ClassListCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

namespace L4Factoidal.OWL.RdfBased.DistinctListCheck
open L4Factoidal.RDF RL
open Model.Expanded.ClassList (enumerated)
open VocabularyTables (owlOntology owlNamedIndividual)
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)

/-- Cell, first entry and rest. An OWL class can itself be a member
of an RDF list of individuals, including the empty class. -/
def cells : List (WfIri × WfIri × WfIri) :=
  [(owlThing,owlNothing,owlNothing),
   (owlNothing,RDFS.rdfProperty,enumerated),
   (enumerated,owlThing,RDFS.rdfsLiteral),
   (RDFS.rdfsLiteral,rdfNil,rdfNil)]

def cellFacts (s x t : WfIri) : List Triple :=
  [⟨.iri s,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri s,rdfFirst,.iri x⟩,
   ⟨.iri s,rdfRest,.iri t⟩,
   ⟨.iri rdfNil,owlMembers,.iri s⟩,
   ⟨.iri rdfNil,owlDistinctMembers,.iri s⟩,
   ⟨.iri x,rdfType,.iri owlThing⟩,
   ⟨.iri x,rdfType,.iri owlNamedIndividual⟩]

def basic : List Triple :=
  [⟨.iri rdfNil,rdfType,.iri owlAllDifferent⟩,
   ⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri RDFS.rdfsClass⟩]

def facts : List Triple := basic ++ cells.flatMap fun p => cellFacts p.1 p.2.1 p.2.2

private def prev (xs : List Triple) (ts : List Term) :=
  (xs.filter fun t => t.p == rdfRest && decide (t.o ∈ ts)).map (·.s.toTerm)

private def entry (xs : List Triple) (ts : List Term) (x : Term) :=
  xs.any fun t => t.p == rdfFirst && decide (t.s.toTerm ∈ ts) && t.o == x

/-- Only membership in the layers and their first values matters.
Conflicting uses are detected when checking the proposed assignment. -/
private def aliases (xs : List Triple) : Term → WfIri :=
  let one := prev xs [.iri rdfNil]
  let two := prev xs one
  let three := prev xs two
  let four := prev xs three
  fun x =>
    if x ∈ one then RDFS.rdfsLiteral
    else if x ∈ two then enumerated
    else if x ∈ three then owlNothing
    else if x ∈ four then owlThing
    else if entry xs one x then rdfNil
    else if entry xs two x then owlThing
    else if entry xs three x then RDFS.rdfProperty
    else if entry xs four x then owlNothing
    else if xs.any fun t => t.s.toTerm == x &&
        (t.p == owlMembers || t.p == owlDistinctMembers ||
        (t.p == rdfType && t.o == .iri owlAllDifferent)) then rdfNil
    else owlThing

def plan (xs : List Triple) : Plan :=
  let assign := aliases xs
  ⟨fun u => assign (.iri u),fun b => assign (.bnode b)⟩

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlMembers || t.p == owlDistinctMembers) &&
    resourceOnly xs && xs.all AliasInput.names &&
    (let chosen := plan xs
     xs.all fun t => decide (ground chosen t ∈ facts))

variable {xs ys : List Triple}

private theorem prev_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys)
    {ts us : List Term} (eq : ∀ t, t ∈ ts ↔ t ∈ us) (x : Term) :
    x ∈ prev xs ts ↔ x ∈ prev ys us := by
  simp only [prev,List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,same,eq]

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have assign : aliases xs = aliases ys := by
    funext x
    have one := prev_congr same (ts := [.iri rdfNil]) (us := [.iri rdfNil]) (fun _ => Iff.rfl)
    have two := prev_congr same one
    have three := prev_congr same two
    have four := prev_congr same three
    simp only [aliases,entry,one,two,three,four,List.any_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,same]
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
end L4Factoidal.OWL.RdfBased.DistinctListCheck
