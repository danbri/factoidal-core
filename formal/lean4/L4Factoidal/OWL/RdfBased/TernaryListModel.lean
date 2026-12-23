/-
A collection interpretation for OWL 2 RDF-Based Semantics (2012),
Tables 5.4 and 5.10. The three class extensions are disjoint here.
The property class has no complement resource in this interpretation.
No such restriction is imposed on other interpretations.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.SeparatedClasses
import L4Factoidal.OWL.RdfBased.TernaryListCheck
import L4Factoidal.OWL.RdfBased.ClassListConsistency

namespace L4Factoidal.OWL.RdfBased.TernaryListCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

variable {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M))
local notation "J" => ClassList.interp lit

theorem sound : GraphDen.HoldsAll J a (.ofList facts) := by
  have h := (ClassList.vocabulary lit false).classes
  intro t ht
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.thing.2 _
  · exact (h.cls.2 _).mpr (ClassList.isClass lit 0)
  · exact (h.cls.2 _).mpr (ClassList.isClass lit 1)
  · exact (h.cls.2 _).mpr h.nothing.1
  · exact h.thing.1
  · exact (ClassList.members lit (cls 4) (cls 18)).mpr
      (.inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩))
  · exact (ClassList.first lit (cls 18) (cls 0)).mpr rfl
  · exact (ClassList.rest lit (cls 18) (cls 19)).mpr ⟨(by intro e; cases e),rfl⟩
  · exact (ClassList.first lit (cls 19) (cls 1)).mpr rfl
  · exact (ClassList.rest lit (cls 19) (cls 15)).mpr ⟨(by intro e; cases e),rfl⟩
  · exact (ClassList.first lit (cls 15) (cls 5)).mpr rfl
  · exact (ClassList.rest lit (cls 15) Model.Expanded.nil).mpr ⟨(by intro e; cases e),rfl⟩
  · exact h.thing.1

variable {xs ys : List Triple} {o : JointDatatypes.Options}

theorem consistent_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (holds (sound _ _) ok)
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) :=
  consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok

/-- Require a fixed object in the conclusion. An unrelated blank
node cannot be forced to denote the property class by the premise. -/
private def missing (p : AliasSearch.Plan) (t : Triple) : Bool :=
  match t.o with
  | .iri u => t.p == owlComplementOf && Rename.target p.change u == RDFS.rdfProperty
  | _ => false

def counter (xs ys : List Triple) : Bool :=
  check xs && resourceOnly ys && ys.all AliasInput.names && ys.any (missing (plan xs))

theorem counter_congr {xs' ys' : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ xs')
    (goal : ∀ t, t ∈ ys ↔ t ∈ ys') : counter xs ys = counter xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,check_congr source,plan_congr source,Legacy.resource_congr goal,
    Bool.and_eq_true,List.all_eq_true,List.any_eq_true,goal]

theorem omitted (ok : counter xs ys = true) :
    ¬ GraphDen.Satisfies (Rename.rename J (plan xs).change) (.ofList ys) := by
  obtain ⟨⟨s,p,t⟩,mem,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  change missing (plan xs) ⟨s,p,t⟩ = true at hit
  unfold missing at hit
  split at hit
  · rename_i u eq
    change t = .iri u at eq
    subst t
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    change p = owlComplementOf ∧ _ at hit
    obtain ⟨rfl,alias⟩ := hit
    rintro ⟨α,holds⟩
    let f := (plan xs).change
    have edge := holds ⟨s,owlComplementOf,.iri u⟩ mem
    change (J).iext ((J).iIri (Rename.target f owlComplementOf))
      (denotSubject (Rename.rename J f) α s)
      ((J).iIri (Rename.target (plan xs).change u)) at edge
    rw [Rename.fixed_target f (by decide +kernel : Rename.protectedName owlComplementOf = true),
      alias] at edge
    exact SeparatedClasses.noComplement lit _ edge
  · contradiction

theorem nonentailment_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have accepted : check xs = true := by
    simp only [counter,Bool.and_eq_true] at ok
    exact ok.1.1.1
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,model,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (holds (sound _ _) accepted)
  intro entails
  have result := entails _ _ _ _ _ model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hy _)).mp result).2
  rw [project_resource] at sol
  exact omitted _ ok sol

theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have accepted : check xs = true := by
    simp only [counter,Bool.and_eq_true] at ok
    exact ok.1.1.1
  exact nonentailment_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names accepted)) hy ok

#print axioms sound
#print axioms consistent_valid
#print axioms consistent
#print axioms counter_congr
#print axioms omitted
#print axioms nonentailment_valid
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.TernaryListCheck
