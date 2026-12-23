/-
OWL 2 RDF-Based Semantics (2012) §§4–5. Informative §8 provides
additional existence conditions for collections and restrictions.
Here we use a second model of the range premises. It has no
owl:onProperty edges and certain resources occur in no rdf:first
pair. Both omissions hold for every conclusion blank assignment.
-/
import L4Factoidal.OWL.RdfBased.SingletonCheck
import L4Factoidal.OWL.RdfBased.EnumerationListModel
import L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonVocabulary

namespace L4Factoidal.OWL.RdfBased.SingletonCounter
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)
open SingletonCheck (plan)
open Model.Expanded.ClassList (enumerated singletonRole classHead)
open AliasSearch (ground blanks)

def additional : List Triple :=
  [⟨.iri classHead,rdfType,.iri owlThing⟩,
   ⟨.iri rdfNil,singletonRole,.iri rdfNil⟩,
   ⟨.iri singletonRole,rdfType,.iri owlInverseFunctionalProperty⟩,
   ⟨.iri singletonRole,rdfType,.iri owlSymmetricProperty⟩,
   ⟨.iri singletonRole,rdfsRange,.iri enumerated⟩]

def facts := EnumerationListCheck.facts ++ additional

private def missing (p : AliasSearch.Plan) (t : Triple) : Bool :=
  t.p == owlOnProperty || (t.p == rdfFirst && match t.o with
    | .iri u => Rename.target p.change u == classHead
    | _ => false)

def check (xs ys : List Triple) : Bool :=
  SingletonCheck.check xs && (xs.any fun t => t.p == rdfFirst) &&
    (let chosen := plan xs
     xs.all fun t => decide (ground chosen t ∈ facts)) &&
    resourceOnly ys && ys.all AliasInput.names && ys.any (missing (plan xs))

variable {xs ys : List Triple}

theorem check_congr {xs' ys' : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ xs')
    (goal : ∀ t, t ∈ ys ↔ t ∈ ys') : check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,SingletonCheck.check_congr source,SingletonCheck.plan_congr source,
    Legacy.resource_congr goal,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,source,goal]

theorem premise (ok : check xs ys = true) : SingletonCheck.check xs = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1

section
variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => ClassList.interp lit

theorem sound (a : BnodeAssignment (U M)) : GraphDen.HoldsAll J a (.ofList facts) := by
  intro t ht
  rw [GraphDen.mem_ofList,facts,List.mem_append] at ht
  rcases ht with base | more
  · exact EnumerationListCheck.sound lit a t base
  have h := ClassList.properties lit
  have p := ClassList.isProperty lit 31
  have loop (x y : U M) : (J).iext (prop 31) x y ↔
      x = Model.Expanded.nil ∧ y = Model.Expanded.nil := SingletonRole.loop lit x y
  simp only [additional,List.mem_cons,List.not_mem_nil,or_false] at more
  rcases more with rfl|rfl|rfl|rfl|rfl
  · exact ClassList.universal lit (cls 18)
  · exact (loop _ _).mpr ⟨rfl,rfl⟩
  · exact (h.inverseFunctional (prop 31)).mpr ⟨p,fun x y z xz yz =>
      ((loop x z).mp xz).1.trans ((loop y z).mp yz).1.symm⟩
  · exact (h.symmetric (prop 31)).mpr ⟨p,fun x y xy =>
      (loop y x).mpr ((loop x y).mp xy).symm⟩
  · exact ((ClassList.relations lit).range _ _).mpr ⟨p,ClassList.isClass lit 8,fun x y xy =>
      (ClassList.exactlyNil lit y).mpr ((loop x y).mp xy).2⟩

/-- The head can be a subject of rdf:first. It never occurs as the
object of rdf:first, including in the new disjoint-class sequence. -/
theorem no_first (x : U M) : ¬ (J).iext ((J).iIri rdfFirst) x ((J).iIri classHead) := by
  have outside : ∀ i : Model.Point, (ClassList.contents i).head? ≠ some (Model.cc 18) :=
    by decide +kernel
  exact fun h => outside _ ((ClassList.first lit _ _).mp h)

theorem omitted (ok : check xs ys = true) :
    ¬ GraphDen.Satisfies (Rename.rename J (plan xs).change) (.ofList ys) := by
  obtain ⟨⟨s,p,o⟩,mem,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  rintro ⟨a,holds⟩
  let f := (plan xs).change
  let i := Rename.rename J f
  have h := holds ⟨s,p,o⟩ mem
  change (J).iext ((J).iIri (Rename.target f p)) (denotSubject i a s) (denotTerm i a o) at h
  simp only [missing,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
  rcases hit with rfl | ⟨rfl,e⟩
  · rw [Rename.fixed_target f (by decide +kernel : Rename.protectedName owlOnProperty = true)] at h
    exact no_link lit _ _ h
  · cases o with
    | iri u =>
      have eq : Rename.target f u = classHead := beq_iff_eq.mp e
      change (J).iext ((J).iIri rdfFirst) (denotSubject i a s) ((J).iIri (Rename.target f u)) at h
      rw [eq] at h
      exact no_first lit _ h
    | _ => contradiction
end

variable {o : JointDatatypes.Options}

theorem nonentailment_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have accepted := premise ok
  have valid : (xs.all fun t => decide (ground (plan xs) t ∈ facts)) = true := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.1.1.2
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,model,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well
    (AliasSearch.holdsOfFacts hx (sound _ _) valid)
  intro entails
  have result := entails _ _ _ _ _ model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hy _)).mp result).2
  rw [project_resource] at sol
  exact omitted _ ok sol

theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have accepted := premise ok
  exact nonentailment_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (SingletonCheck.names accepted)) hy ok

#print axioms check_congr
#print axioms sound
#print axioms no_first
#print axioms omitted
#print axioms nonentailment_valid
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.SingletonCounter
