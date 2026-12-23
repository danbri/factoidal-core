/-
Finite countermodel search on projected resource graphs, OWL 2
RDF-Based Semantics §§4.4–4.5 and Table 5.8. Each graph is checked
at one joint datatype map and one choice of RDF and tuple semantics.
A failed search leaves the semantic question open.
-/
import L4Factoidal.OWL.RdfBased.IntegerRangeModel
import L4Factoidal.OWL.RdfBased.BasisAssignment
import L4Factoidal.OWL.RdfBased.EmptyRangeCheck

namespace L4Factoidal.OWL.RdfBased.IntegerRangeCounter
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)
open DS.Numeric (integerType inBounds)
open VocabularyTables (owlOntology)

/-- k indexes the pair 1 and k + 2. Search just past each finite
positive upper bound in the integer family and include the pair 1,2. -/
private def candidates : List Nat :=
  [2,128,256,32768,65536,2147483648,4294967296,9223372036854775808,
   18446744073709551616].map fun n => n - 2

/-- Give all fresh property names one common interpretation. Protected
names keep their meanings across both the premise and the goal. -/
private def plan : AliasSearch.Plan := ⟨fun _ => owlMaxCardinality,fun _ => owlThing⟩

private def containsBoth (k : Nat) (t : WfIri) : Prop :=
  inBounds t 1 ∧ inBounds t ((k + 2 : Nat) : Int)

private instance (k : Nat) (t : WfIri) : Decidable (containsBoth k t) := by
  unfold containsBoth
  infer_instance

private def accepts (k : Nat) (t : Triple) : Bool :=
  match t.o with
  | .iri b =>
    (t.p == rdfType && b == owlOntology) ||
    match t.s with
    | .iri p => Rename.target plan.change p == owlMaxCardinality &&
       ((t.p == rdfType && b == owlDatatypeProperty) ||
        (t.p == rdfsRange && Rename.protectedName b && decide (containsBoth k b)))
    | _ => false
  | _ => false

/-- Only a ground counterexample is admitted. A different assignment
of a blank node in the conclusion can never repair this range triple. -/
private def missed (k : Nat) : Triple → Bool
  | ⟨.iri p,q,.iri b⟩ => Rename.target plan.change p == owlMaxCardinality &&
      q == rdfsRange && Rename.protectedName b && decide (integerType b ∧ ¬ containsBoth k b)
  | _ => false

def check (xs ys : List Triple) : Bool :=
  (ys.any fun t => t.p == rdfsRange) && resourceOnly xs && resourceOnly ys &&
    xs.all AliasInput.names && EmptyRangeCheck.check ys &&
    candidates.any (fun k => xs.all (accepts k) && ys.any (missed k))

variable {xs ys : List Triple}

theorem check_congr {xs' ys' : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ xs')
    (goal : ∀ t, t ∈ ys ↔ t ∈ ys') : check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,resourceOnly,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    EmptyRangeCheck.check_congr goal,source,goal]

section
variable (o : JointDatatypes.Options) (pair : XmlPair o) (k : Nat)
    (lit : WfLiteral → U (family o pair))
local notation "J" => MaximumRole.interp (IntegerRangeModel.bounds o pair k) lit
local notation "K" => Rename.rename J plan.change

private theorem assigned (ok : xs.all (accepts k) = true) :
    GraphDen.HoldsAll K (AliasSearch.blanks J plan) (.ofList xs) := by
  rintro ⟨s,p,b⟩ mem
  have hit := List.all_eq_true.mp ok _ mem
  cases b with
  | iri t =>
    simp only [accepts,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
    rcases hit with ⟨rfl,rfl⟩ | hit
    · exact IntegerRangeModel.ontology o pair k lit _
    cases s with
    | bnode => contradiction
    | iri i =>
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
      change (J).iext ((J).iIri (Rename.target plan.change p))
        ((J).iIri (Rename.target plan.change i)) ((J).iIri (Rename.target plan.change t))
      rcases hit with ⟨name,⟨rfl,rfl⟩ | ⟨⟨rfl,fixed⟩,both⟩⟩
      · rw [name]
        exact IntegerRangeModel.data_property o pair k lit
      · rw [name,Rename.fixed_target _ fixed]
        exact (IntegerRangeModel.range_iff o pair k lit (DS.Numeric.inBounds_type both.1)).mpr both
  | _ => contradiction

private theorem omitted (ok : ys.any (missed k) = true) :
    ¬ GraphDen.Satisfies K (.ofList ys) := by
  obtain ⟨⟨s,p,b⟩,mem,hit⟩ := List.any_eq_true.mp ok
  rintro ⟨a,holds⟩
  have edge := holds _ mem
  cases s <;> cases b <;> try contradiction
  rename_i i t
  simp only [missed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  obtain ⟨⟨⟨name,rfl⟩,fixed⟩,int,no⟩ := hit
  change (J).iext ((J).iIri rdfsRange) ((J).iIri (Rename.target plan.change i))
    ((J).iIri (Rename.target plan.change t)) at edge
  rw [name,Rename.fixed_target _ fixed] at edge
  exact no ((IntegerRangeModel.range_iff o pair k lit int).mp edge)
end

variable {o : JointDatatypes.Options}

theorem nonentailment_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  obtain ⟨k,_,gate⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨all,miss⟩ := Bool.and_eq_true_iff.mp gate
  let lit : WfLiteral → U (family o pair) := fun _ => Model.Expanded.nil
  let b := MaximumRole.basis o pair iri tag r accept lit (fun _ => False)
    (fun _ h => h.elim) (IntegerRangeModel.bounds o pair k)
  have base := (b.carrier (IntegerRangeModel.laws o pair k lit iri tag r b multiple)).complete
  obtain ⟨_,model,sat⟩ := BasisAssignment.witness b plan base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (assigned o pair k lit all)
  intro entails
  have result := entails _ _ _ _ _ model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hy _)).mp result).2
  rw [project_resource] at sol
  exact omitted o pair k lit miss sol

theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have safe : xs.all AliasInput.names = true := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.1.2
  exact nonentailment_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx safe) hy ok

theorem goal_consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 ys hy) := by
  simp only [check,Bool.and_eq_true] at ok
  exact EmptyRangeCheck.consistent pair tag r multiple hy ok.1.2

#print axioms check_congr
#print axioms assigned
#print axioms omitted
#print axioms nonentailment_valid
#print axioms nonentailment
#print axioms goal_consistent
end L4Factoidal.OWL.RdfBased.IntegerRangeCounter
