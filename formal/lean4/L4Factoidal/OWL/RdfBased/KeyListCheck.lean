/-
OWL 2 RDF-Based Semantics (2012), Tables 5.11 and 5.14.

A model search for mixed graphs with owl:hasKey. In this candidate
the class has one member. The property names can co-denote the
universal relation, even when one of the shared values is a literal.
The input graph is a set. Only the RDF sequence has positions.
-/
import L4Factoidal.OWL.RdfBased.EnumerationListCheck
import L4Factoidal.OWL.RdfBased.PropertyListCheck
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.ProjectedLiterals

namespace L4Factoidal.OWL.RdfBased.KeyListCheck
open L4Factoidal.RDF Spec2004 RL
open AliasSearch (Plan ground blanks)
open Model.Expanded.ClassList (enumerated)
open VocabularyTables (owlTopObjectProperty)

/-- The links use exactly the same cells as the property-chain
witness. The singleton class is the one used for enumerations. -/
def facts : List Triple :=
  [⟨.iri enumerated,owlHasKey,.iri owlDatatypeProperty⟩,
   ⟨.iri enumerated,owlHasKey,.iri RDFS.rdfsContainerMembershipProperty⟩] ++
  PropertyListCheck.facts ++ EnumerationListCheck.basic

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.s.toTerm == x && t.p == owlHasKey then enumerated
  else if xs.any fun t => t.s.toTerm == x && t.p == rdfRest && t.o == .iri rdfNil then
    RDFS.rdfsContainerMembershipProperty
  else if xs.any fun t => (t.p == owlHasKey && t.o == x) ||
      (t.s.toTerm == x && (t.p == rdfFirst || t.p == rdfRest)) then
    owlDatatypeProperty
  else if xs.any fun t => t.p == rdfFirst && t.o == x then owlTopObjectProperty
  else rdfNil

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

/-- Only the universal relation can discharge a literal edge here.
All other predicates require a checked ground resource fact. -/
def verify (ps : List Triple) (chosen : Plan) (xs : List Triple) : Bool :=
  xs.all fun t =>
    let u := ground chosen t
    u.p == owlTopObjectProperty || (t.o.toSubject?.isSome && decide (u ∈ ps))

private def literal : Term → Bool
  | .literal _ => true
  | _ => false

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlHasKey) && (xs.any fun t => t.p == rdfFirst) &&
    (xs.any fun t => literal t.o) && AliasProjection.compatible xs &&
    ProjectedLiterals.check xs && verify facts (plan xs) xs

variable {xs ys : List Triple}

/-- Extensionality.
Says: two enumerations of a graph give the same alias proposal.
Does not say: every graph admits one of these proposals. -/
theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

/-- Extensionality.
Says: changing the order or multiplicity of triples preserves acceptance.
Does not say: changing a list's rdf:first or rdf:rest edges preserves it. -/
theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,verify,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,plan_congr same,same]

/-- Assignment soundness.
Says: verified facts and a universal relation give every edge of each
RDF 2004 preimage. Even plain and typed objects need no common value.
Does not say: all the vocabulary conditions of an interpretation hold. -/
theorem edges {i : RDF.Interp} {chosen : Plan} {ps : List Triple}
    (top : ∀ x y, i.iext (i.iIri owlTopObjectProperty) x y)
    (proved : GraphDen.HoldsAll i (blanks i chosen) (.ofList ps))
    (ok : verify ps chosen xs = true)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (l : Assignment i) :
    ∀ (t : Statement), g t →
      let j := Rename.rename i chosen.change
      j.iext (j.iIri t.p) (denotSubject j (blanks i chosen) t.s)
        ((Rename.assign l chosen.change).object (blanks i chosen) t.o) := by
  rintro ⟨s,p,o⟩ ht
  let t : Statement := ⟨s,p,o⟩
  have hit : t.project (pg _ ht) ∈ GraphDen.ofList xs := by
    rw [← eq]
    exact Graph2004.mem_project_iff.mpr ⟨_,ht,rfl⟩
  have checked := List.all_eq_true.mp ok _ hit
  rcases Bool.or_eq_true_iff.mp checked with all | member
  · have same : Rename.target chosen.change p = owlTopObjectProperty := beq_iff_eq.mp all
    change i.iext (i.iIri (Rename.target chosen.change p)) _ _
    rw [same]
    exact top _ _
  · obtain ⟨res,yes⟩ := Bool.and_eq_true_iff.mp member
    have mem : ground chosen (t.project (pg _ ht)) ∈ ps := of_decide_eq_true yes
    have given := proved _ mem
    cases o with
    | iri | bnode => cases s <;> exact given
    | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
    | typed => contradiction

#print axioms plan_congr
#print axioms check_congr
#print axioms edges
end L4Factoidal.OWL.RdfBased.KeyListCheck
