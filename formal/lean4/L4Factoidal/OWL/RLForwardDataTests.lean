/-
Separate first-order RL/RDF rule proofs for four forward translations.
The first three come from RL-labelled fixtures. The fourth tests the
rule theory on a graph that has a negative RL label.
-/
import L4Factoidal.OWL.RLForwardData
import L4Factoidal.OWL.MappingForwardInputs
import L4Factoidal.OWL.MappingForwardCheck
import L4Factoidal.OWL.RdfBased.JointValueClashCheck

namespace L4Factoidal.OWL.RL.FO.Forward.Tests
open L4Factoidal.RDF Spec2004 Mapping.ForwardData Mapping.ForwardData.Examples
open RdfBased.JointDatatypes RdfBased.JointValueClash

/-- Check existence separately. Table 8 uses the validity of typed
literal IRIs in each graph under consideration. -/
def Refuted (doc : Struct.Ontology) : Prop :=
  (∃ g, Maps doc.written g) ∧
  ∀ (o : Options) iri tag r g, Maps doc.written g → g.Valid (rdf o iri tag r).syntaxRules →
    ∀ extra, ¬ FO.Consistent (rdf o iri tag r) g extra

/-- Rule transfer.
Says: A checked value distinction suffices for the translated functionality
clash.
Does not say: Every lexical inequality is a distinction. -/
private theorem by_functionality {doc : Struct.Ontology} {q x : WfIri} {s t : Typed}
    (ok : Check.supported doc = true) (fp : Has doc.written (.functional q))
    (one : Link doc.written q x s) (two : Link doc.written q x t)
    (apart : Different s t) : Refuted doc := by
  refine ⟨Check.exists_map ok,?_⟩
  intro o iri tag r g trans valid extra
  obtain ⟨_,_,_,_,lx,ly,ne⟩ := different o apart
  exact functional trans fp one two (mapped (literal_valid trans valid one) lx)
    (mapped (literal_valid trans valid two) ly) ne

/-- Functionality control.
Says: The two required integer fillers are incompatible with functionality.
Does not say: Nonfunctional properties have at most one filler. -/
theorem distinct_ages : Refuted ages := by
  apply by_functionality (q := p) (x := a) (s := ⟨"18",xsdInteger⟩) (t := ⟨"19",xsdInteger⟩)
  · decide +kernel
  · exact Check.mem.mp (by decide +kernel)
  · exact .inr (Check.mem.mp (by decide +kernel))
  · exact .inr (Check.mem.mp (by decide +kernel))
  · decide +kernel

/-- Signed-zero control.
Says: The two float values clash under functionality.
Does not say: Signed integer zero has the same distinction. -/
theorem float_zero : Refuted (zeros single "+0.0" "-0.0") := by
  apply by_functionality (q := children) (x := meg)
    (s := ⟨"+0.0",DS.Floating.Format.single.iri⟩) (t := ⟨"-0.0",DS.Floating.Format.single.iri⟩)
  · decide +kernel
  · exact Check.mem.mp (by decide +kernel)
  · exact .inl (Check.mem.mp (by decide +kernel))
  · exact .inl (Check.mem.mp (by decide +kernel))
  · decide +kernel

/-- Range control.
Says: A required string value violates the integer range.
Does not say: Its datatype must be inferred from the spelling. -/
theorem string_integer : Refuted wrongRange := by
  refine ⟨Check.exists_map (by decide +kernel),?_⟩
  intro o iri tag r g trans valid extra
  let t : Typed := ⟨"aString",xsdString⟩
  have link : Link wrongRange.written p a t := .inr (Check.mem.mp (by decide +kernel))
  have decl : Has wrongRange.written (.range p xsdInteger) := Check.mem.mp (by decide +kernel)
  obtain ⟨_,_,_,lx,out⟩ := RdfBased.JointValueClash.outside o (a := t)
    (u := xsdInteger) (by decide +kernel)
  exact range trans decl link (mapped (literal_valid trans valid link) lx)
    (by unfold Supported; decide +kernel) (Forward.outside (by decide +kernel) out)

/-- Complement control.
Says: The property forces membership in the excluded class.
Does not say: The two restriction nodes are equal. -/
theorem excluded_member : Refuted (exclusion ageClass) := by
  refine ⟨Check.exists_map (by decide +kernel),?_⟩
  intro o iri tag r g trans _ extra
  apply excluded (q := p) (x := a) (a := ageClass) (t := ⟨"18",xsdInteger⟩) trans
  · exact .inr (Check.mem.mp (by decide +kernel))
  · exact Check.mem.mp (by decide +kernel)
  · exact Check.mem.mp (by decide +kernel)

#print axioms distinct_ages
#print axioms float_zero
#print axioms string_integer
#print axioms excluded_member
end L4Factoidal.OWL.RL.FO.Forward.Tests
