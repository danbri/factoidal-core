/-
A finite assignment client for OWL 2 RDF-Based Semantics (2012),
Tables 5.4 and 5.9. The interpretation has seven cells. Six linked
cells hold the universal class. A separate singleton holds the empty
class. The aliases are checked against ground facts in that model.
Neither the length bound nor the aliases constrain the OWL semantics.
-/
import L4Factoidal.OWL.RdfBased.AliasModel
import L4Factoidal.OWL.RdfBased.AliasInput

namespace L4Factoidal.OWL.RdfBased.ClassListCheck
open L4Factoidal.RDF RL
open VocabularyTables (owlOntology owlNamedIndividual owlDisjointUnionOf)
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)

/-- A singleton disjoint union is possible. Repeating the universal
class in two disjoint positions would force its extension to be empty. -/
def basic : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlThing⟩,
   ⟨.iri owlThing,rdfType,.iri RDFS.rdfsClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlThing,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri owlThing,rdfType,.iri RDFS.rdfsResource⟩,
   ⟨.iri owlThing,rdfsSubClassOf,.iri owlThing⟩,
   ⟨.iri owlThing,owlEquivalentClass,.iri owlThing⟩,
   ⟨.iri owlThing,owlDisjointUnionOf,.iri owlIrreflexiveProperty⟩,
   ⟨.iri owlNothing,rdfType,.iri owlClass⟩,
   ⟨.iri owlNothing,owlComplementOf,.iri owlThing⟩,
   ⟨.iri owlThing,owlDisjointWith,.iri owlNothing⟩]

def cells : List (WfIri × WfIri) :=
  [(owlFunctionalProperty,owlInverseFunctionalProperty),
   (owlInverseFunctionalProperty,owlSymmetricProperty),
   (owlSymmetricProperty,owlAsymmetricProperty),
   (owlAsymmetricProperty,owlReflexiveProperty),
   (owlReflexiveProperty,owlIrreflexiveProperty),
   (owlIrreflexiveProperty,rdfNil)]

def cellFacts (c t : WfIri) : List Triple :=
  [⟨.iri c,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri c,rdfFirst,.iri owlThing⟩,
   ⟨.iri c,rdfRest,.iri t⟩,
   ⟨.iri owlThing,owlIntersectionOf,.iri c⟩,
   ⟨.iri owlThing,owlUnionOf,.iri c⟩]

/-- A separate list represents the singleton containing owl:Nothing.
The empty class is disjoint with itself. The list has one member. -/
def singleton : List Triple :=
  [⟨.iri owlTransitiveProperty,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri owlTransitiveProperty,rdfFirst,.iri owlNothing⟩,
   ⟨.iri owlTransitiveProperty,rdfRest,.iri rdfNil⟩,
   ⟨.iri owlNothing,owlIntersectionOf,.iri owlTransitiveProperty⟩,
   ⟨.iri owlNothing,owlUnionOf,.iri owlTransitiveProperty⟩,
   ⟨.iri owlNothing,owlDisjointUnionOf,.iri owlTransitiveProperty⟩,
   ⟨.iri owlNothing,owlDisjointWith,.iri owlNothing⟩,
   ⟨.iri owlNothing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlNothing,rdfType,.iri RDFS.rdfsClass⟩,
   ⟨.iri owlNothing,rdfsSubClassOf,.iri owlNothing⟩,
   ⟨.iri owlNothing,owlEquivalentClass,.iri owlNothing⟩]

def facts : List Triple := basic ++ singleton ++ cells.flatMap fun p => cellFacts p.1 p.2

/-- A rest path of exactly n edges to rdf:nil. This is a criterion
for proposing assignments, independent of the first values. -/
def toNil (g : GraphDen) : Nat → Term → Prop
  | 0, x => x = .iri rdfNil
  | n+1, x => ∃ t ∈ g, t.p = rdfRest ∧ toNil g n t.o ∧ t.s.toTerm = x

private def layer (xs : List Triple) : Nat → List Term
  | 0 => [.iri rdfNil]
  | n+1 =>
    let prev := layer xs n
    (xs.filter fun t => t.p == rdfRest && decide (t.o ∈ prev)).map fun t => t.s.toTerm

private theorem layer_iff (xs : List Triple) (n : Nat) (x : Term) :
    x ∈ layer xs n ↔ toNil (.ofList xs) n x := by
  induction n generalizing x with
  | zero => simp [layer,toNil]
  | succ n ih =>
    simp only [layer,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,ih,toNil,GraphDen.mem_ofList,and_assoc]

/-- Prefer the shortest available path. A cell without a known
distance is tried at the last position. A cycle or incompatible
alternative rest edge still has to pass verification below. Try
the empty class for a complement subject or disjointness object. -/
private def aliases (xs : List Triple) : Term → WfIri :=
  let one := layer xs 1
  let two := layer xs 2
  let three := layer xs 3
  let four := layer xs 4
  let five := layer xs 5
  let six := layer xs 6
  fun x =>
    if x ∈ one then owlIrreflexiveProperty
    else if x ∈ two then owlReflexiveProperty
    else if x ∈ three then owlAsymmetricProperty
    else if x ∈ four then owlSymmetricProperty
    else if x ∈ five then owlInverseFunctionalProperty
    else if x ∈ six then owlFunctionalProperty
    else if xs.any fun t => t.s.toTerm == x && (t.p == rdfFirst || t.p == rdfRest) then
      owlIrreflexiveProperty
    else if xs.any fun t => (t.p == owlComplementOf && t.s.toTerm == x) ||
        (t.p == owlDisjointWith && t.o == x) then owlNothing
    else owlThing

private def candidate (assign : Term → WfIri) : Plan :=
  ⟨fun u => assign (.iri u),fun b => assign (.bnode b)⟩

private def emptyAliases (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.s.toTerm == x && (t.p == rdfFirst || t.p == rdfRest)
    then owlTransitiveProperty else owlNothing

/-- For singleton lists, try mapping the named classes and their
expressions to the empty class when the original assignment fails.
The final ground check still tests the complete graph. -/
def plan (xs : List Triple) : Plan :=
  let original := candidate (aliases xs)
  if (xs.all fun t => t.p != rdfRest || t.o == .iri rdfNil) &&
      !(xs.all fun t => decide (ground original t ∈ facts))
    then candidate (emptyAliases xs) else original

/-- Require an actual rdf:first edge. All occurrences of a resource
share one interpretation, even in nested or overlapping collections.
The ground check preserves protected names. -/
def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == rdfFirst) && resourceOnly xs && xs.all AliasInput.names &&
    (let chosen := plan xs
     xs.all fun t => decide (ground chosen t ∈ facts))

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have g : GraphDen.ofList xs = .ofList ys := GraphDen.ext same
  have eq : aliases xs = aliases ys := by
    funext x
    have agree (n : Nat) : x ∈ layer xs n ↔ x ∈ layer ys n := by
      rw [layer_iff,layer_iff,g]
    simp only [aliases,agree,List.any_eq_true,same]
  have eqEmpty : emptyAliases xs = emptyAliases ys := by
    funext x
    simp only [emptyAliases,List.any_eq_true,same]
  have allEq (f : Triple → Bool) : xs.all f = ys.all f := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,same]
  simp only [plan,eq,eqEmpty,allEq]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Legacy.resource_congr same,plan_congr same,same]

section
variable (ok : check xs = true)
include ok

theorem hasFirst : (xs.any fun t => t.p == rdfFirst) = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1

theorem resource : resourceOnly xs = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.2

theorem names : xs.all AliasInput.names = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.2

theorem accepted : (xs.all fun t => decide (ground (plan xs) t ∈ facts)) = true :=
  (Bool.and_eq_true_iff.mp ok).2
end

theorem holds {i : RDF.Interp}
    (sound : GraphDen.HoldsAll i (blanks i (plan xs)) (.ofList facts))
    (ok : check xs = true) :
    GraphDen.HoldsAll (Rename.rename i (plan xs).change) (blanks i (plan xs)) (.ofList xs) :=
  AliasSearch.holdsOfFacts (resource ok) sound (accepted ok)

#print axioms layer_iff
#print axioms plan_congr
#print axioms check_congr
#print axioms accepted
#print axioms holds
end L4Factoidal.OWL.RdfBased.ClassListCheck
