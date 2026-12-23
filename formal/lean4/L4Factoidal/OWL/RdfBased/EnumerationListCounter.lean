/-
A countermodel search for OWL 2 RDF-Based Semantics (2012), Definition
4.5 and Table 5.4. The union condition is quantified over actual
sequence readings. Even extensionally correct unions need not have
an owl:unionOf edge in the absence of the §8 comprehension conditions.
-/
import L4Factoidal.OWL.RdfBased.EnumerationListModel

namespace L4Factoidal.OWL.RdfBased.EnumerationListCounter
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)
open EnumerationListCheck (plan)
open Model.Expanded.ClassList (enumerated)

private def missing (p : AliasSearch.Plan) (t : Triple) : Bool :=
  match t.s with
  | .iri u => t.p == owlUnionOf && Rename.target p.change u == enumerated
  | .bnode _ => false

/-- The subject must be fixed by an IRI in the conclusion. A goal
blank node cannot be forced to use a premise blank node's assignment. -/
def check (xs ys : List Triple) : Bool :=
  EnumerationListCheck.check xs && (xs.any fun t => t.p == rdfFirst || t.p == rdfRest) &&
    resourceOnly ys && ys.all AliasInput.names && ys.any (missing (plan xs))

variable {xs ys : List Triple}

theorem check_congr {xs' ys' : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ xs')
    (goal : ∀ t, t ∈ ys ↔ t ∈ ys') : check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,EnumerationListCheck.check_congr source,EnumerationListCheck.plan_congr source,
    Legacy.resource_congr goal,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,source,goal]

/-- In this interpretation the only possible union subjects are the
empty, universal and property classes. No resource can witness an edge from
the singleton, regardless of how a conclusion binds its list head. -/
theorem no_union {M : Family} (lit : WfLiteral → U M) (y : U M) :
    ¬ (ClassList.interp lit).iext ((ClassList.interp lit).iIri owlUnionOf)
      ((ClassList.interp lit).iIri enumerated) y := by
  intro edge
  rcases (ClassList.union lit (cls 8) y).mp edge with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> cases e

theorem omitted {M : Family} (lit : WfLiteral → U M) (ok : check xs ys = true) :
    ¬ GraphDen.Satisfies (Rename.rename (ClassList.interp lit) (plan xs).change) (.ofList ys) := by
  obtain ⟨⟨s,p,o⟩,mem,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  cases s with
  | bnode => contradiction
  | iri u =>
    simp only [missing,Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨rfl,e⟩ := hit
    rintro ⟨a,holds⟩
    let i := ClassList.interp lit
    let f := (plan xs).change
    have h := holds ⟨.iri u,owlUnionOf,o⟩ mem
    change i.iext (i.iIri (Rename.target f owlUnionOf)) (i.iIri (Rename.target (plan xs).change u))
      (denotTerm (Rename.rename i f) a o) at h
    rw [Rename.fixed_target f (by decide +kernel : Rename.protectedName owlUnionOf = true),e] at h
    exact no_union lit _ h

variable {o : JointDatatypes.Options}

theorem nonentailment_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have accepted : EnumerationListCheck.check xs = true := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.1.1.1
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,model,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well
    (EnumerationListCheck.holds (EnumerationListCheck.sound _ _) accepted)
  intro entails
  have result := entails _ _ _ _ _ model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hy _)).mp result).2
  rw [project_resource] at sol
  exact omitted _ ok sol

theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have accepted : EnumerationListCheck.check xs = true := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.1.1.1
  exact nonentailment_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (EnumerationListCheck.names accepted)) hy ok

#print axioms check_congr
#print axioms no_union
#print axioms omitted
#print axioms nonentailment_valid
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.EnumerationListCounter
