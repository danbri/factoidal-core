/-
Resource-only clients of OWL 2 RDF-Based Semantics, Tables 5.10–5.13.
The ground interpretation already contains the three disjoint
properties and the two-property chain. Acceptance reuses that one
interpretation with a checked assignment of all input names.
-/
import L4Factoidal.OWL.RdfBased.ClassListConsistency
import L4Factoidal.OWL.RdfBased.RoleListCheck

namespace L4Factoidal.OWL.RdfBased.RoleListCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)
open ClassList (roleValue)

variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => ClassList.interp lit

theorem sound (a : BnodeAssignment (U M)) : GraphDen.HoldsAll J a (.ofList facts) := by
  intro t ht
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ClassList.universal lit Model.Expanded.nil
  · exact ClassList.isProperty lit 17
  · exact ClassList.isProperty lit 0
  · exact ClassList.isProperty lit 31
  · exact ClassList.isProperty lit 24
  · exact (ClassList.members lit (prop 24) (.base 55)).mpr
      (.inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩)
  · exact (ClassList.first lit (.base 55) (prop 17)).mpr rfl
  · exact (ClassList.rest lit (.base 55) (.base 56)).mpr ⟨(by intro e; cases e),rfl⟩
  · exact (ClassList.first lit (.base 56) (prop 0)).mpr rfl
  · exact (ClassList.rest lit (.base 56) (.base 57)).mpr ⟨(by intro e; cases e),rfl⟩
  · exact (ClassList.first lit (.base 57) (prop 31)).mpr rfl
  · exact (ClassList.rest lit (.base 57) Model.Expanded.nil).mpr ⟨(by intro e; cases e),rfl⟩
  · exact (prop_edge lit 17 Model.Expanded.nil (.base 47)).mpr
      ((data_link _ _).mpr ⟨rfl,by change (Model.ext 2).testBit 47 = true; decide +kernel⟩)
  · exact ClassList.universal lit Model.Expanded.nil
  · exact (prop_edge lit 31 Model.Expanded.nil Model.Expanded.nil).mpr
      ((self_pair _ _).mpr ⟨rfl,rfl⟩)
  · exact (prop_edge lit 18 (prop 0) (.base 56)).mpr ((chain_link _ _).mpr
      (.inr (.inr (.inl ⟨(classOf lit 1 _).mp (ClassList.isProperty lit 0),.inr rfl⟩))))

/-- The first target never occurs as a list item, even at a head
outside the image of the graph terms. -/
theorem no_first (x : U M) : ¬ (J).iext ((J).iIri rdfFirst) x ((J).iIri roleValue) := by
  have outside : ∀ i : Model.Point, (ClassList.contents i).head? ≠ some 47 := by decide +kernel
  exact fun h => outside _ ((ClassList.first lit _ _).mp h)

/-- The model can satisfy a chain with an empty path relation while
rdf:type itself fails transitivity. -/
theorem nontransitive :
    ¬ icext J ((J).iIri rdfType) ((J).iIri owlTransitiveProperty) := by
  intro h
  have hit := (classOf lit 15 (prop 0)).mp h
  exact (by decide +kernel : ¬ (Model.ext 15).testBit 0 = true) hit

variable {xs ys : List Triple} {o : JointDatatypes.Options} {why : Obstruction}

theorem consistent_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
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

theorem omitted (ok : refutes why xs ys = true) :
    ¬ GraphDen.Satisfies (Rename.rename J (plan xs).change) (.ofList ys) := by
  obtain ⟨⟨s,p,t⟩,mem,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  rintro ⟨α,all⟩
  let f := (plan xs).change
  let i := Rename.rename J f
  have h := all ⟨s,p,t⟩ mem
  change (J).iext ((J).iIri (Rename.target f p)) (denotSubject i α s) (denotTerm i α t) at h
  cases why with
  | missingFirst =>
    cases t with
    | iri u =>
      change (p == rdfFirst && Rename.target f u == roleValue) = true at hit
      simp only [Bool.and_eq_true,beq_iff_eq] at hit
      obtain ⟨rfl,e⟩ := hit
      change (J).iext ((J).iIri rdfFirst) _ ((J).iIri (Rename.target f u)) at h
      rw [e] at h
      exact no_first lit _ h
    | _ => contradiction
  | nontransitive =>
    cases s with
    | bnode _ => contradiction
    | iri u =>
      cases t with
      | iri v =>
        change (p == rdfType && v == owlTransitiveProperty && Rename.target f u == rdfType) = true at hit
        simp only [Bool.and_eq_true,beq_iff_eq] at hit
        obtain ⟨⟨rfl,rfl⟩,e⟩ := hit
        change (J).iext ((J).iIri rdfType) ((J).iIri (Rename.target f u))
          ((J).iIri owlTransitiveProperty) at h
        rw [e] at h
        exact nontransitive lit h
      | _ => contradiction

theorem refutation (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : refutes why xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have accepted : check xs = true := by
    simp only [refutes,Bool.and_eq_true] at ok
    exact ok.1.1.1
  exact CollectionWitness.nonentailment pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names accepted)) hy (plan xs)
    (fun _ => holds (sound _ _) accepted) (fun _ => omitted _ ok)

theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) :=
  refutation (why := .missingFirst) pair tag r multiple hx hy ok

#print axioms sound
#print axioms no_first
#print axioms nontransitive
#print axioms consistent_valid
#print axioms consistent
#print axioms omitted
#print axioms refutation
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.RoleListCheck
