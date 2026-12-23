/-
Soundness of the collection assignment check for resource graphs.
Use the complete interpretation with its original rdf:first relation.
Its facet space is the image of the specified datatype facets.
-/
import L4Factoidal.OWL.RdfBased.ClassListModel
import L4Factoidal.OWL.RdfBased.BasisAssignment
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListCarrier
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.CollectionWitness
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck Model.Expanded
open AliasSearch (Plan blanks)
open JointDatatypes (rdf)

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs ys : List Triple}

/-- A checked assignment concerns the whole premise with one fixed
blank-node scope. The conclusion ranges over all assignments. -/
def Realises (plan : Plan) (xs : List Triple) : Prop :=
  ∀ {M : Family} (lit : WfLiteral → U M),
    GraphDen.HoldsAll (Rename.rename (ClassList.interp lit) plan.change)
      (blanks (ClassList.interp lit) plan) (.ofList xs)

theorem consistent (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (plan : Plan) (sat : Realises plan xs) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,result⟩ := BasisAssignment.witness b plan base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (sat _)
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,result⟩

theorem nonentailment (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (plan : Plan) (sat : Realises plan xs)
    (miss : ∀ {M : Family} (lit : WfLiteral → U M),
      ¬ GraphDen.Satisfies (Rename.rename (ClassList.interp lit) plan.change) (.ofList ys)) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,model,truth⟩ := BasisAssignment.witness b plan base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (sat _)
  intro entails
  have result := entails _ _ _ _ _ model (by rintro _ rfl; exact truth) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hy _)).mp result).2
  rw [project_resource] at sol
  exact miss _ sol

#print axioms consistent
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.CollectionWitness

namespace L4Factoidal.OWL.RdfBased.ClassListCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) :=
  CollectionWitness.consistent pair accept hx well (plan xs) (fun _ => holds (sound _ _) ok)

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) :=
  consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok

#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.ClassListCheck
