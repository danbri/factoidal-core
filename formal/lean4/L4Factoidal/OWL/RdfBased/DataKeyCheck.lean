/-
OWL 2 RDF-Based Semantics (2012), Tables 5.13–5.14.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A sufficient consistency check for graphs with an inverse-functional
data property or a key on one such property. Use one candidate source
for all literal assertions. The range can contain any number of values.
The search and its choice of aliases impose no condition on other models.
-/
import L4Factoidal.OWL.RdfBased.AliasModel
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
import L4Factoidal.OWL.RdfBased.ProjectedLiterals

namespace L4Factoidal.OWL.RdfBased.DataKeyCheck
open L4Factoidal.RDF Spec2004 RL
open AliasSearch (Plan ground blanks)
open Model.Expanded.ClassList (dataKeyProperty dataKeyCell)
open VocabularyTables (owlOntology owlNamedIndividual)

/-- Resource edges of the candidate. In this model, a fresh class
can denote owl:Thing, including when it is the subject of a key. -/
def facts : List Triple :=
  [⟨.iri dataKeyProperty,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri dataKeyProperty,rdfType,.iri owlInverseFunctionalProperty⟩,
   ⟨.iri dataKeyProperty,rdfType,.iri RDFS.rdfProperty⟩,
   ⟨.iri owlThing,owlHasKey,.iri dataKeyCell⟩,
   ⟨.iri dataKeyCell,rdfFirst,.iri dataKeyProperty⟩,
   ⟨.iri dataKeyCell,rdfRest,.iri rdfNil⟩,
   ⟨.iri dataKeyCell,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri RDFS.rdfsClass⟩,
   ⟨.iri rdfNil,rdfType,.iri owlThing⟩,
   ⟨.iri rdfNil,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri rdfNil,rdfType,.iri owlOntology⟩]

private def literal : Term → Bool
  | .literal _ => true
  | _ => false

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.s.toTerm == x && (t.p == owlHasKey ||
      t.p == rdfType && (t.o == .iri owlClass || t.o == .iri RDFS.rdfsClass)) then owlThing
  else if xs.any fun t => (t.p == owlHasKey && t.o == x) ||
      (t.s.toTerm == x && (t.p == rdfFirst || t.p == rdfRest)) then dataKeyCell
  else if xs.any fun t => (t.p == rdfFirst && t.o == x) ||
      (x == .iri t.p && literal t.o) ||
      (t.s.toTerm == x && t.p == rdfType &&
       (t.o == .iri owlDatatypeProperty || t.o == .iri owlInverseFunctionalProperty)) then
    dataKeyProperty
  else rdfNil

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

/-- Verify all positions after renaming. The data edge requires both
the designated source and property, even for a known literal. -/
def verify (chosen : Plan) (xs : List Triple) : Bool :=
  xs.all fun t =>
    let u := ground chosen t
    if literal t.o then u.s == .iri rdfNil && u.p == dataKeyProperty
    else decide (u ∈ facts)

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlHasKey ||
    t.p == rdfType && t.o == .iri owlInverseFunctionalProperty) &&
  (xs.any fun t => literal t.o) && AliasProjection.compatible xs &&
  ProjectedLiterals.check xs && verify (plan xs) xs

variable {xs ys : List Triple}

/-- Extensionality.
Says: the proposed aliases depend only on the graph's triples.
Does not say: the proposal works for all consistent graphs. -/
theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

/-- Extensionality.
Says: duplicate or reordered triples cannot change acceptance.
Does not say: different key lists have the same interpretation. -/
theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,verify,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,plan_congr same,same]

/-- Assignment soundness.
Says: resource facts and the relation from rdf:nil to literal values
give every edge of each original RDF 2004 graph under one assignment.
Does not say: the projected literal uniquely determines its syntax. -/
theorem edges {i : RDF.Interp} {chosen : Plan}
    (data : ∀ y, icext i y (i.iIri RDFS.rdfsLiteral) →
      i.iext (i.iIri dataKeyProperty) (i.iIri rdfNil) y)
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
      u.s == .iri rdfNil && u.p == dataKeyProperty else decide (u ∈ facts)) = true at checked
  by_cases h : literal (t.o.project (pg _ ht)) = true
  · rw [if_pos h,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at checked
    have lit : icext i ((Rename.assign l chosen.change).object (blanks i chosen) o)
        (i.iIri RDFS.rdfsLiteral) := by
      cases o with
      | iri | bnode => contradiction
      | plain x => obtain ⟨_,_ | _⟩ := x <;> exact lv _ ht _ rfl
      | typed => exact lv _ ht _ rfl
    have edge : i.iext (i.iIri u.p) (denotSubject i (blanks i chosen) u.s)
        ((Rename.assign l chosen.change).object (blanks i chosen) o) := by
      rw [checked.1,checked.2]
      exact data _ lit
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
#print axioms edges
end L4Factoidal.OWL.RdfBased.DataKeyCheck
