/-
OWL 2 RDF-Based Semantics (2012), Tables 5.8 and 5.14.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A candidate countermodel for a key on a proper subclass. The
candidate uses a singleton class and the universal relation. It
checks every edge of the graph after assigning its names. In
particular, the absence of a type assertion is never taken as
a proof of non-membership in the class.
-/
import L4Factoidal.OWL.RdfBased.KeyListCheck

namespace L4Factoidal.OWL.RdfBased.ScopedKeyCheck
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlTopObjectProperty owlOntology owlNamedIndividual)
open Model.Expanded.ClassList (enumerated)
open AliasSearch (Plan)

private abbrev cell := RDFS.rdfsContainerMembershipProperty

/-- Ground resource facts used by the verifier. The universal relation
also accounts for all the literal edges. -/
def facts : List Triple :=
  [⟨.iri enumerated,rdfType,.iri owlClass⟩,
   ⟨.iri enumerated,rdfType,.iri RDFS.rdfsClass⟩,
   ⟨.iri enumerated,owlHasKey,.iri cell⟩,
   ⟨.iri cell,rdfFirst,.iri owlTopObjectProperty⟩,
   ⟨.iri cell,rdfRest,.iri rdfNil⟩,
   ⟨.iri cell,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri rdfNil,rdfType,.iri enumerated⟩,
   ⟨.iri rdfNil,rdfType,.iri owlOntology⟩,
   ⟨.iri rdfNil,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri owlThing,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri rdfNil,owlSameAs,.iri rdfNil⟩]

private def literal : Term → Bool
  | .literal _ => true
  | _ => false

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.s.toTerm == x && t.p == owlHasKey then enumerated
  else if xs.any fun t => t.p == owlHasKey && t.o == x then cell
  else if xs.any fun t => t.p == rdfFirst && t.o == x then owlTopObjectProperty
  else if xs.any fun t => t.s.toTerm == x && t.p == rdfType &&
      t.o != .iri owlNamedIndividual then rdfNil
  else owlThing

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

/-- A separate assignment can witness the consistency of a conclusion
equating the individuals. It too must pass the edge check. -/
def together : Plan := ⟨fun _ => rdfNil,fun _ => rdfNil⟩

def accepts (p : Plan) (xs : List Triple) : Bool :=
  AliasProjection.compatible xs && ProjectedLiterals.check xs && KeyListCheck.verify facts p xs

/-- Only two named endpoints can be refuted by inspecting their
fixed aliases. Blank nodes in a conclusion can be reassigned. -/
def separated (p : Plan) (t : Triple) : Bool :=
  match t.s, t.o with
  | .iri u, .iri v =>
    let f := Rename.target p.change
    t.p == owlSameAs && ((f u == rdfNil && f v == owlThing) ||
      (f u == owlThing && f v == rdfNil))
  | _, _ => false

def counter (xs ys : List Triple) : Bool :=
  (xs.any fun t => t.p == owlHasKey) && (xs.any fun t => t.p == rdfFirst) &&
    (xs.any fun t => literal t.o) && accepts (plan xs) xs &&
    ys.any (separated (plan xs)) && accepts together ys

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

theorem accepts_congr (p : Plan) (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    accepts p xs = accepts p ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,KeyListCheck.verify,Bool.and_eq_true,List.all_eq_true,same,
    AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same]

/-- Presentation independence on both sides of the proposed entailment. -/
theorem counter_congr {xs' ys' : List Triple}
    (src : ∀ t, t ∈ xs ↔ t ∈ xs') (dst : ∀ t, t ∈ ys ↔ t ∈ ys') :
    counter xs ys = counter xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,Bool.and_eq_true,List.any_eq_true,src,dst,plan_congr src,
    accepts_congr _ src,accepts_congr _ dst]

#print axioms plan_congr
#print axioms accepts_congr
#print axioms counter_congr
end L4Factoidal.OWL.RdfBased.ScopedKeyCheck
