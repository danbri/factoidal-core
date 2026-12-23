/-
A finite assignment client for OWL 2 RDF-Based Semantics (2012),
Tables 5.4 and 5.9. A supplied interpretation has six collection cells,
each with the universal class as first element. The aliases are checked
against ground facts in that interpretation. Neither the length bound
nor the chosen aliases constrain the OWL sequence semantics.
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

def facts : List Triple := basic ++ cells.flatMap fun p => cellFacts p.1 p.2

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

def plan (xs : List Triple) : Plan :=
  let assign := aliases xs
  ⟨fun u => assign (.iri u),fun b => assign (.bnode b)⟩

/-- Require an actual rdf:first edge. All occurrences of a resource
share one interpretation, even in nested or overlapping collections.
The ground check preserves protected names. -/
def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == rdfFirst) && resourceOnly xs && xs.all AliasInput.names &&
    xs.all fun t => decide (ground (plan xs) t ∈ facts)

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have g : GraphDen.ofList xs = .ofList ys := GraphDen.ext same
  have eq : aliases xs = aliases ys := by
    funext x
    have agree (n : Nat) : x ∈ layer xs n ↔ x ∈ layer ys n := by
      rw [layer_iff,layer_iff,g]
    simp only [aliases,agree,List.any_eq_true,same]
  rw [plan,plan,eq]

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
