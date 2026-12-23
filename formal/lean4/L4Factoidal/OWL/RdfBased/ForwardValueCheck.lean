/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.1–4.4 and Table 5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Transfer the finite lexical tests to the assignment in a single
interpretation. Coverage of the typed terms comes from the caller.
An unrecognised reading cannot witness equality or inequality.
-/
import L4Factoidal.OWL.RdfBased.ForwardConflict
import L4Factoidal.OWL.RdfBased.JointValueClashCheck

namespace L4Factoidal.OWL.RdfBased.ForwardValueCheck
open L4Factoidal.RDF Spec2004 JointDatatypes

/-- Two successful readings with the same value. -/
def Equal (s t : Typed) : Prop :=
  (JointValueClash.read s).isSome ∧ JointValueClash.read s = JointValueClash.read t

instance (s t : Typed) : Decidable (Equal s t) := by
  unfold Equal
  infer_instance

variable {o : Options} {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
  {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
  {p : Parameters i} {e : Domain o → i.idom} {s t : Typed} {u : WfIri}
  (sem : Rdf2004.Interpretation (rdf o iri tag r) multiple v l p e)

section
include sem

/-- Value equality.
Says: equal recognised values denote one resource under the assignment.
Does not say: the two RDF terms are equal. -/
theorem equal (cs : v.typed s) (ct : v.typed t) (test : Equal s t) :
    l.typed s = l.typed t := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp test.1
  have a := JointValueClash.lexical o (JointValueClash.read_sound hx)
  have b := JointValueClash.lexical o (JointValueClash.read_sound (test.2.symm.trans hx))
  exact (Forward.typed_value sem cs a).trans (Forward.typed_value sem ct b).symm

/-- Value separation.
Says: distinct recognised values remain distinct after embedding.
Does not say: unequal spellings necessarily denote distinct resources. -/
theorem different (cs : v.typed s) (ct : v.typed t) (test : JointValueClash.Different s t) :
    l.typed s ≠ l.typed t := by
  obtain ⟨_,_,x,y,a,b,ne⟩ := JointValueClash.different o test
  rw [Forward.typed_value sem cs a,Forward.typed_value sem ct b]
  exact fun eq => ne (Forward.same_value sem ((direct o).lexical_mem a)
    ((direct o).lexical_mem b) eq)

/-- Range exclusion.
Says: a recognised value outside a mapped datatype cannot belong to
its class extension in this interpretation.
Does not say: the original typed literal is ill formed. -/
theorem outside (cs : v.typed s) (test : JointValueClash.Outside s u) :
    ¬ icext i (l.typed s) (i.iIri u) := by
  obtain ⟨_,name,x,a,no⟩ := JointValueClash.outside o test
  rw [Forward.typed_value sem cs a]
  intro mem
  obtain ⟨y,inRange,eq⟩ := Forward.in_space sem name mem
  exact no ((Forward.same_value sem inRange ((direct o).lexical_mem a) eq) ▸ inRange)

end

#print axioms equal
#print axioms different
#print axioms outside

-- The integer family shares a zero. Floating values preserve its sign.
#guard Equal ⟨"0",xsdInteger⟩ ⟨"-0",RL.xsdUnsignedInt⟩
#guard Equal ⟨"-0",xsdInteger⟩ ⟨"0",RL.xsdUnsignedInt⟩
#guard JointValueClash.Different ⟨"-0",DS.Floating.Format.single.iri⟩
  ⟨"0",DS.Floating.Format.single.iri⟩
#guard JointValueClash.Outside ⟨"-INF",DS.Floating.Format.single.iri⟩ DS.Numeric.realIRI
#guard JointValueClash.Outside ⟨"6542145",xsdInteger⟩ RL.xsdByte
#guard ¬ JointValueClash.Outside ⟨"127",xsdInteger⟩ RL.xsdByte
#guard ¬ Equal ⟨"bad",xsdInteger⟩ ⟨"bad",xsdInteger⟩
#guard ¬ JointValueClash.Different ⟨"bad",xsdInteger⟩ ⟨"0",xsdInteger⟩

end L4Factoidal.OWL.RdfBased.ForwardValueCheck
