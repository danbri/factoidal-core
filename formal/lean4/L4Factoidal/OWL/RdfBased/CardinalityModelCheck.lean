/-
Consistency checks with a finite table of ground resource facts and
a separate test for numeric objects. The assignment is global. The
caller must prove that the proposed interpretation satisfies both
the table and every accepted numeric edge.
-/
import L4Factoidal.OWL.RdfBased.AliasModel
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.ProjectedLiterals
import L4Factoidal.OWL.RdfBased.MaximumNumerals

namespace L4Factoidal.OWL.RdfBased.CardinalityModelCheck
open L4Factoidal.RDF Spec2004 RL
open AliasSearch (Plan ground blanks)

def literal : Term → Bool
  | .literal _ => true
  | _ => false

private def accepts (subject : WfIri → WfIri) (facts : List Triple)
    (numeric : WfIri → Term → Bool) (chosen : Plan) (t : Triple) : Bool :=
  let u := ground chosen t
  if literal t.o then u.s == .iri (subject u.p) && numeric u.p t.o else decide (u ∈ facts)

/-- The numeric subject may depend on the predicate after renaming.
All triples must still use one assignment. -/
def verifyBy (subject : WfIri → WfIri) (facts : List Triple) (numeric : WfIri → Term → Bool)
    (chosen : Plan) (xs : List Triple) : Bool :=
  xs.all (accepts subject facts numeric chosen)

def verifyAt (subject : WfIri) (facts : List Triple) (numeric : WfIri → Term → Bool)
    (chosen : Plan) (xs : List Triple) : Bool :=
  xs.all (accepts (fun _ => subject) facts numeric chosen)

abbrev verify := verifyAt owlThing

variable {xs facts : List Triple} {numeric : WfIri → Term → Bool}

/-- Soundness.
Says: verified facts and numeric edges suffice for every statement of
the graph under the same renaming and assignment.
Does not say: the proposed interpretation meets the semantic tables. -/
theorem edgesBy {subject : WfIri → WfIri} {i : RDF.Interp} {chosen : Plan}
    (proved : GraphDen.HoldsAll i (blanks i chosen) (.ofList facts))
    (ok : verifyBy subject facts numeric chosen xs = true)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (l : Assignment i)
    (bound : ∀ (p : WfIri) (o : Object) (po : o.Projectable),
      numeric p (o.project po) = true →
        i.iext (i.iIri p) (i.iIri (subject p)) ((Rename.assign l chosen.change).object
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
  change (if literal term then u.s == .iri (subject u.p) && numeric u.p term
    else decide (u ∈ facts)) = true at checked
  by_cases h : literal term = true
  · rw [if_pos h] at checked
    simp only [Bool.and_eq_true,beq_iff_eq] at checked
    obtain ⟨source,num⟩ := checked
    have edge : i.iext (i.iIri u.p) (denotSubject i (blanks i chosen) u.s)
        ((Rename.assign l chosen.change).object (blanks i chosen) o) := by
      rw [source]
      exact bound _ o (pg _ ht) num
    cases s <;> exact edge
  · rw [if_neg h] at checked
    have mem : u ∈ facts := of_decide_eq_true checked
    have given := proved u mem
    cases o with
    | iri | bnode => cases s <;> exact given
    | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
    | typed => contradiction

/-- Specialisation.
Says: the same argument applies with a single fixed numeric subject.
Does not say: every interpretation gives all restrictions one subject. -/
theorem edges {subject : WfIri} {i : RDF.Interp} {chosen : Plan}
    (proved : GraphDen.HoldsAll i (blanks i chosen) (.ofList facts))
    (ok : verifyAt subject facts numeric chosen xs = true)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (l : Assignment i)
    (bound : ∀ (p : WfIri) (o : Object) (po : o.Projectable),
      numeric p (o.project po) = true →
        i.iext (i.iIri p) (i.iIri subject) ((Rename.assign l chosen.change).object
          (blanks i chosen) o)) :
    ∀ (t : Statement), g t →
      let j := Rename.rename i chosen.change
      j.iext (j.iIri t.p) (denotSubject j (blanks i chosen) t.s)
        ((Rename.assign l chosen.change).object (blanks i chosen) t.o) :=
  edgesBy (subject := fun _ => subject) proved ok eq l bound

#print axioms edgesBy
#print axioms edges
end L4Factoidal.OWL.RdfBased.CardinalityModelCheck
