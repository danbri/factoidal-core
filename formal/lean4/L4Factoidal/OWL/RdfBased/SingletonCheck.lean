/-
A sufficient model search for OWL 2 RDF-Based Semantics, Tables 5.5,
5.6, 5.8, 5.12 and 5.13. Assign a nonempty enumeration and the
existential restriction to the class {rdf:nil}. Try a self-inverse
property with the single pair (rdf:nil,rdf:nil). Every asserted
triple must hold under the same assignment, including list triples.
-/
import L4Factoidal.OWL.RdfBased.EnumerationListCheck

namespace L4Factoidal.OWL.RdfBased.SingletonCheck
open L4Factoidal.RDF RL
open Model.Expanded.ClassList (enumerated singletonRole classHead)
open EnumerationListCheck (prev prev_congr cellFacts)
open VocabularyTables (owlOntology owlNamedIndividual)
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)

def basic : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri classHead,rdfType,.iri owlThing⟩,
   ⟨.iri enumerated,rdfType,.iri owlClass⟩,
   ⟨.iri enumerated,rdfType,.iri owlRestriction⟩,
   ⟨.iri enumerated,owlEquivalentClass,.iri enumerated⟩,
   ⟨.iri enumerated,owlOnProperty,.iri singletonRole⟩,
   ⟨.iri enumerated,owlSomeValuesFrom,.iri owlThing⟩,
   ⟨.iri enumerated,owlSomeValuesFrom,.iri enumerated⟩,
   ⟨.iri rdfNil,rdfType,.iri enumerated⟩,
   ⟨.iri rdfNil,rdfType,.iri owlThing⟩,
   ⟨.iri rdfNil,rdfType,.iri owlOntology⟩,
   ⟨.iri rdfNil,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri rdfNil,singletonRole,.iri rdfNil⟩]

def roles : List Triple :=
  [⟨.iri singletonRole,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri singletonRole,rdfType,.iri owlInverseFunctionalProperty⟩,
   ⟨.iri singletonRole,rdfType,.iri owlFunctionalProperty⟩,
   ⟨.iri singletonRole,rdfType,.iri owlSymmetricProperty⟩,
   ⟨.iri singletonRole,rdfType,.iri owlTransitiveProperty⟩,
   ⟨.iri singletonRole,owlInverseOf,.iri singletonRole⟩,
   ⟨.iri singletonRole,rdfsDomain,.iri enumerated⟩,
   ⟨.iri singletonRole,rdfsRange,.iri enumerated⟩]

def cells := (RDFS.rdfsClass,RDFS.rdfsClass) :: EnumerationListCheck.cells

def facts := basic ++ roles ++ cells.flatMap fun p => cellFacts p.1 p.2

/-- The last two positions have separate resources. Earlier cells
may coincide. No limit on the number of preceding positions is needed. -/
private def aliases (xs : List Triple) : Term → WfIri :=
  let one := prev xs [.iri rdfNil]
  let two := prev xs one
  fun x =>
    if x ∈ one then RDFS.rdfsLiteral
    else if x ∈ two then RDFS.rdfProperty
    else if xs.any fun t => t.s.toTerm == x && t.p == rdfRest then RDFS.rdfsClass
    else if xs.any fun t => Term.iri t.p == x ||
        (t.s.toTerm == x && (t.p == rdfsDomain || t.p == rdfsRange || t.p == owlInverseOf ||
          (t.p == rdfType && t.o == .iri owlObjectProperty))) ||
        (t.o == x && (t.p == owlOnProperty || t.p == owlInverseOf)) then singletonRole
    else if xs.any fun t => (t.s.toTerm == x && (t.p == owlOneOf || t.p == owlOnProperty ||
          t.p == owlEquivalentClass)) || (t.o == x && (t.p == owlEquivalentClass ||
          t.p == rdfsDomain || t.p == rdfsRange)) then enumerated
    else if xs.any fun t => t.p == rdfType && (t.o == x ||
        (t.s.toTerm == x && t.o == .iri owlClass)) then owlThing
    -- A name constrained only by membership in Thing can denote the
    -- head of the class list. This resource is never a list item.
    else if xs.all fun t => t.o != x && (t.s.toTerm != x || (t.p == rdfType && t.o == .iri owlThing))
      then classHead
    else rdfNil

def plan (xs : List Triple) : Plan :=
  let assign := aliases xs
  ⟨fun u => assign (.iri u),fun b => assign (.bnode b)⟩

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlOneOf) && resourceOnly xs && xs.all AliasInput.names &&
    (let chosen := plan xs
     xs.all fun t => decide (ground chosen t ∈ facts))

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have assign : aliases xs = aliases ys := by
    funext x
    have one := prev_congr same (ts := [.iri rdfNil]) (us := [.iri rdfNil]) (fun _ => Iff.rfl)
    have two := prev_congr same one
    simp only [aliases,one,two,List.any_eq_true,List.all_eq_true,same]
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
end L4Factoidal.OWL.RdfBased.SingletonCheck
