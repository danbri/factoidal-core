/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4–4.5 and Table 5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An assignment for a group of disjoint data properties. Each property
can relate a separate subject to every literal value. We check every
statement with a single assignment, including repeated occurrences of
blank nodes and protected names. The search is incomplete.
-/
import L4Factoidal.OWL.RdfBased.AliasModel
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
import L4Factoidal.OWL.RdfBased.ProjectedLiterals

namespace L4Factoidal.OWL.RdfBased.DataGroupModelCheck
open L4Factoidal.RDF Spec2004 RL
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)
open Model.Expanded.ClassList (dataHead dataTail dataLeft dataRight dataKeyProperty dataKeyCell)
open VocabularyTables (owlOntology)

def facts : List Triple :=
  [⟨.iri rdfNil,rdfType,.iri owlOntology⟩,
   ⟨.iri dataLeft,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri dataRight,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri dataKeyProperty,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri owlBottomObjectProperty,rdfType,.iri owlAllDisjointProperties⟩,
   ⟨.iri owlBottomObjectProperty,owlMembers,.iri dataHead⟩,
   ⟨.iri dataHead,rdfFirst,.iri dataLeft⟩,
   ⟨.iri dataHead,rdfRest,.iri dataTail⟩,
   ⟨.iri dataTail,rdfFirst,.iri dataRight⟩,
   ⟨.iri dataTail,rdfRest,.iri dataKeyCell⟩,
   ⟨.iri dataKeyCell,rdfFirst,.iri dataKeyProperty⟩,
   ⟨.iri dataKeyCell,rdfRest,.iri rdfNil⟩]

private def literal : Term → Bool
  | .literal _ => true
  | _ => false

private def cell (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlMembers && t.o == x then dataHead
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x && t.o == .iri rdfNil then
    dataKeyCell
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x then dataTail
  else if xs.any fun t => t.p == owlMembers && t.s.toTerm == x then owlBottomObjectProperty
  else rdfNil

private def entry (xs : List Triple) (x : Term) (c : WfIri) : Bool :=
  xs.any fun t => t.p == rdfFirst && t.o == x && cell xs t.s.toTerm == c

private def subjectOf (xs : List Triple) (x : Term) (c : WfIri) : Bool :=
  xs.any fun t => t.s.toTerm == x && literal t.o && entry xs (.iri t.p) c

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if entry xs x dataHead then dataLeft
  else if entry xs x dataTail then dataRight
  else if entry xs x dataKeyCell then dataKeyProperty
  else if subjectOf xs x dataHead then owlTransitiveProperty
  else if subjectOf xs x dataTail then dataKeyCell
  else cell xs x

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

def acceptsData (s : Subject) (p : WfIri) : Bool :=
  ((s == .iri owlTransitiveProperty && p == dataLeft) ||
  (s == .iri dataKeyCell && p == dataRight)) ||
  (s == .iri rdfNil && p == dataKeyProperty)

def verify (chosen : Plan) (xs : List Triple) : Bool :=
  xs.all fun t =>
    let u := ground chosen t
    if literal t.o then acceptsData u.s u.p else decide (u ∈ facts)

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == rdfType && t.o == .iri owlAllDisjointProperties) &&
  (xs.any fun t => literal t.o) && AliasProjection.compatible xs &&
  ProjectedLiterals.check xs && verify (plan xs) xs

/-- The missing list item must be a fixed name in the goal. -/
def missing (p : Plan) : Triple → Bool
  | ⟨_,q,.iri u⟩ => q == rdfFirst && Rename.target p.change u == owlTransitiveProperty
  | _ => false

def counter (xs ys : List Triple) : Bool :=
  check xs && resourceOnly ys && AliasProjection.compatible ys && ys.any (missing (plan xs))

variable {xs ys : List Triple}

/-- Extensionality.
Says: alias proposals depend only on set membership.
Does not say: every possible satisfying assignment will be found. -/
theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have cells : cell xs = cell ys := by
    funext x
    simp only [cell,List.any_eq_true,same]
  have values : entry xs = entry ys := by
    funext x c
    apply Bool.eq_iff_iff.mpr
    simp only [entry,cells,List.any_eq_true,same]
  have subjects : subjectOf xs = subjectOf ys := by
    funext x c
    apply Bool.eq_iff_iff.mpr
    simp only [subjectOf,values,List.any_eq_true,same]
  simp only [plan,alias,cells,values,subjects]

/-- Extensionality.
Says: ordering and duplicates do not affect acceptance.
Does not say: blank-node scope can be ignored. -/
theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,verify,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,plan_congr same,same]

/-- Extensionality.
Says: the countermodel check respects both input sets.
Does not say: the list being described by the triples can be reordered. -/
theorem counter_congr {xs' ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    counter xs ys = counter xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,check_congr source,plan_congr source,Legacy.resource_congr goal,
    AliasProjection.compatible_congr goal,Bool.and_eq_true,List.any_eq_true,goal]

/-- Assignment soundness.
Says: resource facts and the three relations to literal values
give every edge of each original RDF 2004 graph under one assignment.
Does not say: the projected literal uniquely determines its syntax. -/
theorem edges {i : RDF.Interp} {chosen : Plan}
    (data : ∀ s p, acceptsData s p = true → ∀ y, icext i y (i.iIri RDFS.rdfsLiteral) →
      i.iext (i.iIri p) (denotSubject i (blanks i chosen) s) y)
    (proved : GraphDen.HoldsAll i (blanks i chosen) (.ofList facts))
    (ok : verify chosen xs = true)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (l : Assignment i)
    (lv : ∀ (t : Statement) (ht : g t) (w : WfLiteral), t.o.project (pg _ ht) = .literal w →
      icext i ((Rename.assign l chosen.change).object (blanks i chosen) t.o)
        (i.iIri RDFS.rdfsLiteral)) :
    ∀ (t : Statement), g t →
      let j := Rename.rename i chosen.change
      j.iext (j.iIri t.p) (denotSubject j (blanks i chosen) t.s)
        ((Rename.assign l chosen.change).object (blanks i chosen) t.o) := by
  rintro ⟨s,q,o⟩ ht
  let t : Statement := ⟨s,q,o⟩
  let u := ground chosen (t.project (pg _ ht))
  have hit : t.project (pg _ ht) ∈ GraphDen.ofList xs := by
    rw [← eq]
    exact Graph2004.mem_project_iff.mpr ⟨_,ht,rfl⟩
  have checked := List.all_eq_true.mp ok _ hit
  change (if literal (t.o.project (pg _ ht)) then
      acceptsData u.s u.p else decide (u ∈ facts)) = true at checked
  by_cases h : literal (t.o.project (pg _ ht)) = true
  · rw [if_pos h] at checked
    have lit : icext i ((Rename.assign l chosen.change).object (blanks i chosen) o)
        (i.iIri RDFS.rdfsLiteral) := by
      cases o with
      | iri | bnode => contradiction
      | plain x => obtain ⟨_,_ | _⟩ := x <;> exact lv _ ht _ rfl
      | typed => exact lv _ ht _ rfl
    have edge : i.iext (i.iIri u.p) (denotSubject i (blanks i chosen) u.s)
        ((Rename.assign l chosen.change).object (blanks i chosen) o) := by
      exact data _ _ checked _ lit
    cases s <;> exact edge
  · rw [if_neg h] at checked
    have mem : u ∈ facts := of_decide_eq_true checked
    have given := proved _ mem
    cases o with
    | iri | bnode => cases s <;> exact given
    | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
    | typed => contradiction

#print axioms plan_congr
#print axioms check_congr
#print axioms counter_congr
#print axioms edges
end L4Factoidal.OWL.RdfBased.DataGroupModelCheck
