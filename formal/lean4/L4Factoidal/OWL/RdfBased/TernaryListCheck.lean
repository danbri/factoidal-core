/-
An assignment client for OWL 2 RDF-Based Semantics, Table 5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Try the three disjoint class extensions of rdfs:Class, rdf:Property
and owl:Nothing in the collection interpretation. Their disjointness
is specific to that interpretation. Every triple must pass the same
ground fact check, even if terms occur in multiple roles.
-/
import L4Factoidal.OWL.RdfBased.ClassListCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

namespace L4Factoidal.OWL.RdfBased.TernaryListCheck
open L4Factoidal.RDF RL
open VocabularyTables (owlOntology)
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)

open Model.Expanded.ClassList (classHead classTail)

def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri RDFS.rdfsClass,rdfType,.iri owlClass⟩,
   ⟨.iri RDFS.rdfProperty,rdfType,.iri owlClass⟩,
   ⟨.iri owlNothing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlAllDisjointClasses⟩,
   ⟨.iri owlThing,owlMembers,.iri classHead⟩,
   ⟨.iri classHead,rdfFirst,.iri RDFS.rdfsClass⟩,
   ⟨.iri classHead,rdfRest,.iri classTail⟩,
   ⟨.iri classTail,rdfFirst,.iri RDFS.rdfProperty⟩,
   ⟨.iri classTail,rdfRest,.iri owlTransitiveProperty⟩,
   ⟨.iri owlTransitiveProperty,rdfFirst,.iri owlNothing⟩,
   ⟨.iri owlTransitiveProperty,rdfRest,.iri rdfNil⟩,
   ⟨.iri owlThing,rdfType,.iri RDFS.rdfsClass⟩]

/-- Try the head named by owl:members and the terminal cell with
rdf:rest rdf:nil. The remaining rest subjects get the middle cell. -/
private def cell (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlMembers && t.o == x then classHead
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x && t.o == .iri rdfNil then
    owlTransitiveProperty
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x then classTail
  else owlThing

private def entry (xs : List Triple) (x : Term) (c : WfIri) : Bool :=
  xs.any fun t => t.p == rdfFirst && t.o == x && cell xs t.s.toTerm == c

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if entry xs x classHead then RDFS.rdfsClass
  else if entry xs x classTail then RDFS.rdfProperty
  else if entry xs x owlTransitiveProperty then owlNothing
  else cell xs x

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

private def candidate (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlMembers) &&
  (xs.any fun t => t.p == rdfType && t.o == .iri owlAllDisjointClasses) &&
  (xs.any fun t => t.p == rdfFirst || t.p == rdfRest)

def check (xs : List Triple) : Bool :=
  candidate xs && resourceOnly xs && xs.all AliasInput.names &&
    (let chosen := plan xs
     xs.all fun t => decide (ground chosen t ∈ facts))

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have cells : cell xs = cell ys := by
    funext x
    simp only [cell,List.any_eq_true,same]
  have values : entry xs = entry ys := by
    funext x c
    apply Bool.eq_iff_iff.mpr
    simp only [entry,cells,List.any_eq_true,same]
  simp only [plan,alias,cells,values]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,candidate,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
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
end L4Factoidal.OWL.RdfBased.TernaryListCheck
