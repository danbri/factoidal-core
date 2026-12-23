/-
A sufficient assignment for OWL 2 RDF-Based Semantics (2012), Table 5.5.
The candidate makes the listed individuals co-denote the resource for
rdf:nil. The construction has its own distinct cells at distances one,
two and three from rdf:nil. The check verifies all triples, so an asserted
distinction between those individuals cannot pass by collapsing names.
-/
import L4Factoidal.OWL.RdfBased.ClassListCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

namespace L4Factoidal.OWL.RdfBased.EnumerationListCheck
open L4Factoidal.RDF RL
open Model.Expanded.ClassList (enumerated)
open VocabularyTables (owlOntology owlNamedIndividual)
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)

def cells : List (WfIri × WfIri) :=
  [(RDFS.rdfsClass,RDFS.rdfProperty),(RDFS.rdfProperty,RDFS.rdfsLiteral),(RDFS.rdfsLiteral,rdfNil)]

def cellFacts (s t : WfIri) : List Triple :=
  [⟨.iri s,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri s,rdfFirst,.iri rdfNil⟩,
   ⟨.iri s,rdfRest,.iri t⟩,
   ⟨.iri enumerated,owlOneOf,.iri s⟩]

def basic : List Triple :=
  [⟨.iri enumerated,rdfType,.iri owlClass⟩,
   ⟨.iri enumerated,rdfType,.iri RDFS.rdfsClass⟩,
   ⟨.iri rdfNil,rdfType,.iri enumerated⟩,
   ⟨.iri rdfNil,rdfType,.iri owlThing⟩,
   ⟨.iri rdfNil,rdfType,.iri owlOntology⟩,
   ⟨.iri rdfNil,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri enumerated,owlEquivalentClass,.iri enumerated⟩,
   ⟨.iri enumerated,rdfsSubClassOf,.iri enumerated⟩,
   ⟨.iri owlBottomObjectProperty,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlBottomObjectProperty,rdfsDomain,.iri enumerated⟩,
   ⟨.iri owlBottomObjectProperty,rdfsRange,.iri enumerated⟩]

def facts : List Triple := basic ++ cells.flatMap fun p => cellFacts p.1 p.2

private def prev (xs : List Triple) (ts : List Term) :=
  (xs.filter fun t => t.p == rdfRest && decide (t.o ∈ ts)).map (·.s.toTerm)

private def aliases (xs : List Triple) : Term → WfIri :=
  let one := prev xs [.iri rdfNil]
  let two := prev xs one
  let three := prev xs two
  fun x =>
    if x ∈ one then RDFS.rdfsLiteral
    else if x ∈ two then RDFS.rdfProperty
    else if x ∈ three then RDFS.rdfsClass
    else if xs.any fun t => t.s.toTerm == x && (t.p == owlOneOf ||
        (t.p == rdfType && (t.o == .iri owlClass || t.o == .iri RDFS.rdfsClass))) then enumerated
    else if xs.any fun t => t.s.toTerm == x && (t.p == rdfsDomain || t.p == rdfsRange)
      then owlBottomObjectProperty
    else rdfNil

def plan (xs : List Triple) : Plan :=
  let assign := aliases xs
  ⟨fun u => assign (.iri u),fun b => assign (.bnode b)⟩

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlOneOf) && resourceOnly xs && xs.all AliasInput.names &&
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
    simp only [aliases,one,two,three,List.any_eq_true,same]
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
end L4Factoidal.OWL.RdfBased.EnumerationListCheck
