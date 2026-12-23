/-
OWL 2 RDF-Based Semantics, Definition 4.4 and Table 5.11.
Verify the ground facts for chains in the full collection model.
The datatype basis and assignment proof are shared with the other
resource-only checks. Aliasing in this model imposes no equalities
on the names in other interpretations.
-/
import L4Factoidal.OWL.RdfBased.PropertyListCheck
import L4Factoidal.OWL.RdfBased.BasisAssignment
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListCarrier
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.PropertyListCheck
open L4Factoidal.RDF Spec2004 RL Model.Expanded SharedRestrictionCheck
open JointDatatypes (rdf)
open VocabularyTables (owlTopObjectProperty)

section
variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => ClassList.interp lit

private theorem link (s : U M) (h : s = cls 6 ∨ s = cls 7) :
    (J).iext ((J).iIri owlPropertyChainAxiom) (prop 13) s :=
  (prop_edge lit 18 _ _).mpr ((chain_chain _ _ h).mpr rfl)

/-- Ground model witness.
Says: all candidate facts hold together in this interpretation.
Does not say: the vocabulary fixes these list cells in all interpretations. -/
theorem sound (a : BnodeAssignment (U M)) : GraphDen.HoldsAll J a (.ofList facts) := by
  have h := ClassList.vocabulary lit false
  have top := h.properties.topObjectProperty
  intro t ht
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ClassList.prop_first lit (cls 6) (.inl rfl)
  · exact ClassList.prop_rest_head lit
  · exact ClassList.prop_first lit (cls 7) (.inr rfl)
  · exact ClassList.prop_rest_tail lit
  · exact link lit (cls 6) (.inl rfl)
  · exact link lit (cls 7) (.inr rfl)
  · exact top.2 _ _
  · exact (h.classes.objectProperty.2 _).mpr top.1
  · exact top.1
  · exact ClassList.universal lit (prop 13)
  · exact ClassList.universal lit (prop 13)
  · exact ClassList.universal lit (prop 13)
  · exact ClassList.universal lit (prop 13)
  · exact ClassList.universal lit (cls 6)
  · exact ClassList.universal lit (cls 7)
end

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

/-- Consistency under an explicit syntax judgement.
Says: every accepted valid resource graph has a model with this datatype basis.
Does not say: a failed check implies inconsistency. -/
theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (holds hx (sound _ _) ok)
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

/-- Consistency with the admitted name policy.
Says: the witness covers both RDF readings and both multiple-property settings.
Does not say: either setting is required for every OWL processor. -/
theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) := by
  have names := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  exact consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx names) ok

#print axioms sound
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.PropertyListCheck
