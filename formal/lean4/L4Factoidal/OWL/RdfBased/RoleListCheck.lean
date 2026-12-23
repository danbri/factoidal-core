/-
Client of OWL 2 RDF-Based Semantics, Tables 5.10–5.11. Try an
assignment using a disjoint group of three properties or its two
property suffix. The latter has an empty path relation, although both
properties have nonempty extensions. Check every asserted triple
under one assignment, including shared terms and protected names.
-/
import L4Factoidal.OWL.RdfBased.ClassListCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

namespace L4Factoidal.OWL.RdfBased.RoleListCheck
open L4Factoidal.RDF RL
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)
open Model.Expanded.ClassList (singletonRole dataKeyProperty roleValue)
open VocabularyTables (owlOntology)

/-- The cells happen to denote the resources named by rdf:first,
rdf:rest and owl:intersectionOf. Each can have several roles. -/
def facts : List Triple :=
  [⟨.iri rdfNil,rdfType,.iri owlOntology⟩,
   ⟨.iri dataKeyProperty,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri rdfType,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri singletonRole,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlBottomObjectProperty,rdfType,.iri owlAllDisjointProperties⟩,
   ⟨.iri owlBottomObjectProperty,owlMembers,.iri rdfFirst⟩,
   ⟨.iri rdfFirst,rdfFirst,.iri dataKeyProperty⟩,
   ⟨.iri rdfFirst,rdfRest,.iri rdfRest⟩,
   ⟨.iri rdfRest,rdfFirst,.iri rdfType⟩,
   ⟨.iri rdfRest,rdfRest,.iri owlIntersectionOf⟩,
   ⟨.iri owlIntersectionOf,rdfFirst,.iri singletonRole⟩,
   ⟨.iri owlIntersectionOf,rdfRest,.iri rdfNil⟩,
   ⟨.iri rdfNil,dataKeyProperty,.iri roleValue⟩,
   ⟨.iri rdfNil,rdfType,.iri owlThing⟩,
   ⟨.iri rdfNil,singletonRole,.iri rdfNil⟩,
   ⟨.iri rdfType,owlPropertyChainAxiom,.iri rdfRest⟩]

private def cell (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlMembers && t.o == x then rdfFirst
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x && t.o == .iri rdfNil then
    owlIntersectionOf
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x then rdfRest
  else if xs.any fun t => t.p == owlMembers && t.s.toTerm == x then owlBottomObjectProperty
  else rdfNil

private def entry (xs : List Triple) (x : Term) (c : WfIri) : Bool :=
  xs.any fun t => t.p == rdfFirst && t.o == x && cell xs t.s.toTerm == c

private def target (xs : List Triple) (x : Term) (c : WfIri) : Bool :=
  xs.any fun t => t.o == x && entry xs (.iri t.p) c

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if entry xs x rdfFirst then dataKeyProperty
  else if entry xs x rdfRest then rdfType
  else if entry xs x owlIntersectionOf then singletonRole
  else if target xs x rdfFirst then roleValue
  else if target xs x rdfRest then owlThing
  else cell xs x

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

private def candidate (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlMembers || t.p == owlPropertyChainAxiom) &&
    (xs.any fun t => t.p == rdfFirst)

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
  have targets : target xs = target ys := by
    funext x c
    apply Bool.eq_iff_iff.mpr
    simp only [target,values,List.any_eq_true,same]
  simp only [plan,alias,cells,values,targets]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,candidate,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Legacy.resource_congr same,plan_congr same,same]

theorem names (ok : check xs = true) : xs.all AliasInput.names = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.2

theorem holds {i : RDF.Interp}
    (sound : GraphDen.HoldsAll i (blanks i (plan xs)) (.ofList facts))
    (ok : check xs = true) :
    GraphDen.HoldsAll (Rename.rename i (plan xs).change) (blanks i (plan xs)) (.ofList xs) := by
  simp only [check,Bool.and_eq_true] at ok
  exact AliasSearch.holdsOfFacts ok.1.1.2 sound ok.2

/-- Both refutations require a fixed name in the target graph.
Blank-node labels in that graph have a separate scope. -/
inductive Obstruction
  | missingFirst
  | nontransitive

def missing (why : Obstruction) (p : Plan) (t : Triple) : Bool :=
  match why, t with
  | .missingFirst, ⟨_,q,.iri u⟩ => q == rdfFirst && Rename.target p.change u == roleValue
  | .nontransitive, ⟨.iri u,q,.iri v⟩ =>
    q == rdfType && v == owlTransitiveProperty && Rename.target p.change u == rdfType
  | _, _ => false

def refutes (why : Obstruction) (xs ys : List Triple) : Bool :=
  check xs && resourceOnly ys && ys.all AliasInput.names && ys.any (missing why (plan xs))

abbrev counter := refutes .missingFirst
abbrev chainCounter := refutes .nontransitive

theorem refutes_congr (why : Obstruction) {xs' ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    refutes why xs ys = refutes why xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [refutes,check_congr source,plan_congr source,Legacy.resource_congr goal,
    Bool.and_eq_true,List.all_eq_true,List.any_eq_true,goal]

theorem counter_congr {xs' ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    counter xs ys = counter xs' ys' :=
  refutes_congr .missingFirst source goal

#print axioms plan_congr
#print axioms check_congr
#print axioms refutes_congr
#print axioms holds
end L4Factoidal.OWL.RdfBased.RoleListCheck
