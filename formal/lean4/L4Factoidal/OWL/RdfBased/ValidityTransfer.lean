/-
Combine two independent RDF-Based answers on the same resource graphs.
A premise model and an entailment suffice for a positive test under
OWL 2 Conformance §3.1.2.1. A countermodel must instead be paired
with a model of the conclusion for §3.1.2.2.
-/
import L4Factoidal.OWL.RdfBased.TestInputs
import L4Factoidal.OWL.RdfBased.ResourceEvidence
import L4Factoidal.OWL.RdfBased.ResourceModels
import L4Factoidal.OWL.RdfBased.DistinctClasses
import L4Factoidal.OWL.RdfBased.JointRangeCheck

namespace L4Factoidal.OWL.RdfBased.ValidityTransfer
open L4Factoidal.RDF Spec2004 JointDatatypes SharedRestrictionCheck
open Model.Expanded (XmlPair)

def model (xs : List Triple) : Bool := (ResourceModels.find xs).isSome

def positive (xs ys : List Triple) : Bool :=
  resourceOnly xs && resourceOnly ys && model xs &&
    ((ResourceEvidence.consequence xs ys).isSome || JointRangeCheck.check xs ys)

def negative (xs ys : List Triple) : Bool :=
  resourceOnly xs && resourceOnly ys && model ys &&
    (AliasJoint.counter xs ys || AliasJointData.counter xs ys || DistinctClasses.counter xs ys ||
     RoleListCheck.counter xs ys || RoleListCheck.chainCounter xs ys)

variable {xs ys xs' ys' : List Triple}

theorem congr (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    positive xs ys = positive xs' ys' ∧ negative xs ys = negative xs' ys' := by
  simp only [positive,negative,model,Legacy.resource_congr source,Legacy.resource_congr goal,
    ResourceModels.find_congr source,ResourceModels.find_congr goal,
    DistinctClasses.counter_congr source goal,
    ResourceEvidence.consequence_congr source goal,JointRangeCheck.check_congr source goal,
    AliasJoint.counter_congr source goal,AliasJointData.counter_congr source goal,
    RoleListCheck.counter,RoleListCheck.chainCounter,RoleListCheck.refutes_congr _ source goal,and_self]

/-- Match the shared parameters of the catalogue witness proofs. -/
noncomputable def specification (o : JointDatatypes.Options) (r : Reading) :=
  rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r

variable {o : JointDatatypes.Options} (pair : XmlPair o) (r : Reading) (multiple : Bool)
include pair

theorem consistent (hx : resourceOnly xs = true) (ok : model xs = true) :
    Rdf2004.Consistent (specification o r) multiple (· = graph2004 xs hx) :=
  ResourceModels.consistent pair r multiple hx ok

theorem positive_valid (hx : resourceOnly xs = true) (hy : resourceOnly ys = true)
    (ok : positive xs ys = true) :
    Rdf2004.ValidReading (specification o r) multiple .positive
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  obtain ⟨sat,hit⟩ := Bool.and_eq_true_iff.mp ok
  apply Rdf2004.valid_positive_iff.mpr
  refine ⟨?_,consistent pair r multiple hx (Bool.and_eq_true_iff.mp sat).2⟩
  rcases Bool.or_eq_true_iff.mp hit with rules | range
  · obtain ⟨proof,found⟩ := Option.isSome_iff_exists.mp rules
    exact ResourceEvidence.positive _ _ found hx hy
  · exact (JointRangeCheck.sound o AliasJoint.admitted (fun t => AliasProjection.language t = true)
      r multiple range).2.2 _ _ (project_resource hx) _ _ (project_resource hy)

theorem negative_valid (hx : resourceOnly xs = true) (hy : resourceOnly ys = true)
    (ok : negative xs ys = true) :
    Rdf2004.ValidReading (specification o r) multiple .negative
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  obtain ⟨sat,hit⟩ := Bool.and_eq_true_iff.mp ok
  apply Rdf2004.valid_negative_iff.mpr
  refine ⟨?_,consistent pair r multiple hy (Bool.and_eq_true_iff.mp sat).2⟩
  simp only [Bool.or_eq_true] at hit
  rcases hit with (((other | distinct) | missing) | chain)
  · rcases other with basic | expanded
    · exact AliasJoint.nonentailment pair _ r multiple hx hy basic
    · exact ((AliasJointData.counter_sound pair r multiple expanded).2.2
        _ _ (project_resource hx) _ _ (project_resource hy)).2
  · exact DistinctClasses.nonentailment pair _ r multiple hx hy distinct
  · exact RoleListCheck.nonentailment pair _ r multiple hx hy missing
  · exact RoleListCheck.refutation (why := .nontransitive) pair _ r multiple hx hy chain

#print axioms congr
#print axioms consistent
#print axioms positive_valid
#print axioms negative_valid
end L4Factoidal.OWL.RdfBased.ValidityTransfer
