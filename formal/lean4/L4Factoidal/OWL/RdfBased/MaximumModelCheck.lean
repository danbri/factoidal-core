/-
OWL 2 RDF-Based Semantics (2012), Tables 5.6 and 5.13.
A sufficient consistency check for both forms of maximum cardinality.
An implementation may search for more assignments. The individual
names below are allowed to co-refer, and each occurrence of the same
IRI or blank node receives the same assignment throughout the graph.
-/
import L4Factoidal.OWL.RdfBased.AliasModel
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.ProjectedLiterals
import L4Factoidal.OWL.RdfBased.MaximumNumerals

namespace L4Factoidal.OWL.RdfBased.MaximumModelCheck
open L4Factoidal.RDF Spec2004 RL
open AliasSearch (Plan ground blanks)
open VocabularyTables (owlOntology owlNamedIndividual)

/-- Safe ground facts for the proposed interpretation. They need not
hold in every model. In particular, the restriction denotes owl:Thing
and its property denotes identity. -/
def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlThing⟩,
   ⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlThing,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri owlThing,owlSameAs,.iri owlThing⟩,
   ⟨.iri owlThing,owlOnProperty,.iri owlSameAs⟩,
   ⟨.iri owlThing,owlOnClass,.iri owlThing⟩,
   ⟨.iri owlThing,rdfsSubClassOf,.iri owlThing⟩,
   ⟨.iri owlThing,owlEquivalentClass,.iri owlThing⟩,
   ⟨.iri owlSameAs,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlSameAs,rdfType,.iri owlFunctionalProperty⟩]

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlOnProperty && t.o == x then owlSameAs else owlThing

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

private def literal : Term → Bool
  | .literal _ => true
  | _ => false

private def isMaximum (p : WfIri) : Bool :=
  p == owlMaxCardinality || p == owlMaxQualifiedCardinality

/-- Check every edge, including the subject and property of a numeral
assertion. A recognised integer in an unrelated triple is insufficient. -/
def verify (chosen : Plan) (xs : List Triple) : Bool :=
  xs.all fun t =>
    let u := ground chosen t
    if literal t.o then
      u.s == .iri owlThing && isMaximum u.p &&
        (MaximumNumerals.checkTerm t.o 1 || MaximumNumerals.checkTerm t.o 2)
    else decide (u ∈ facts)

def check (xs : List Triple) : Bool :=
  (xs.any fun t => isMaximum t.p && literal t.o) &&
    AliasProjection.compatible xs && ProjectedLiterals.check xs && verify (plan xs) xs

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,verify,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,plan_congr same,same]

/-- The ground facts and the two numerical rows suffice to recover
all statements in every projecting RDF 2004 graph. -/
theorem edges {i : RDF.Interp} {chosen : Plan}
    (proved : GraphDen.HoldsAll i (blanks i chosen) (.ofList facts))
    (ok : verify chosen xs = true)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (l : Assignment i)
    (bound : ∀ (p : WfIri), (p = owlMaxCardinality ∨ p = owlMaxQualifiedCardinality) →
      ∀ (o : Object) (po : o.Projectable) (k : Nat), (k = 1 ∨ k = 2) →
        MaximumNumerals.checkTerm (o.project po) k = true →
        i.iext (i.iIri p) (i.iIri owlThing) ((Rename.assign l chosen.change).object
          (blanks i chosen) o)) :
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
  let term := t.o.project (pg _ ht)
  change (if literal term then u.s == .iri owlThing && isMaximum u.p &&
    (MaximumNumerals.checkTerm term 1 || MaximumNumerals.checkTerm term 2)
    else decide (u ∈ facts)) = true at checked
  by_cases h : literal term = true
  · rw [if_pos h] at checked
    simp only [isMaximum,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at checked
    obtain ⟨⟨source,pred⟩,num⟩ := checked
    have edge : i.iext (i.iIri u.p) (denotSubject i (blanks i chosen) u.s)
        ((Rename.assign l chosen.change).object (blanks i chosen) o) := by
      rw [source]
      exact num.elim (bound _ pred o (pg _ ht) 1 (.inl rfl))
        (bound _ pred o (pg _ ht) 2 (.inr rfl))
    cases s <;> exact edge
  · rw [if_neg h] at checked
    have mem : u ∈ facts := of_decide_eq_true checked
    have given := proved u mem
    cases o with
    | iri | bnode => cases s <;> exact given
    | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
    | typed => contradiction

#print axioms plan_congr
#print axioms check_congr
#print axioms edges
end L4Factoidal.OWL.RdfBased.MaximumModelCheck
