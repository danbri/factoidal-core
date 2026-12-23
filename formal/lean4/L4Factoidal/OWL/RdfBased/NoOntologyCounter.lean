/-
OWL 2 RDF-Based Semantics §§4–5 (2012).
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A finite presentation requiring an instance of owl:Ontology can be
false in a model where IX is empty. Independently show consistency of
the full conclusion in the expanded model where IX is universal.
This client makes no inference from the absence of an explicit header.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.NoOntologyExistence
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.BasisAssignment

namespace L4Factoidal.OWL.RdfBased.NoOntologyCounter
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open VocabularyTables (owlOntology)
open AliasUniversal (residual)
open AliasSearch (Plan acceptsExtended findExtended)
open JointDatatypes (rdf)

private def header (t : Triple) : Bool :=
  t.p == rdfType && t.o == .iri owlOntology

/-- Try a common assignment first. The protected namespaces keep their
denotations. The fallback can also propose distinct names for resources. -/
private def choose (xs : List Triple) : Option Plan :=
  let p : Plan := ⟨fun _ => owlThing,fun _ => owlThing⟩
  if acceptsExtended p xs then some p else findExtended xs

/-- Only the consistency check on the goal may remove declarations
that hold automatically in the expanded model. -/
def check (xs ys : List Triple) : Bool :=
  ys.any header && resourceOnly xs && resourceOnly ys &&
    xs.all AliasInput.names && ys.all AliasInput.names &&
    (choose xs).isSome && (choose (residual ys)).isSome

variable {xs ys : List Triple}

/-- Search certificate.
Says: each proposed assignment establishes every required ground fact.
Does not say: a suitable assignment will always be found. -/
private theorem accepted {p : Plan} (ok : choose xs = some p) :
    acceptsExtended p xs = true := by
  dsimp only [choose] at ok
  split at ok
  · cases ok
    assumption
  · exact AliasSearch.acceptedExtended ok

/-- Invariance.
Says: assignment search depends only on membership in the given graph.
Does not say: every satisfactory assignment is considered. -/
private theorem choose_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : choose xs = choose ys := by
  simp only [choose,AliasSearch.acceptsExtended_congr _ same,
    AliasSearch.findExtended_congr same]

/-- Invariance.
Says: order and duplicate statements in either presentation do not affect the check.
Does not say: merging distinct blank nodes preserves the result. -/
theorem check_congr {xs' ys' : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ xs')
    (goal : ∀ t, t ∈ ys ↔ t ∈ ys') : check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,resourceOnly,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,source,goal,
    choose_congr source,choose_congr (AliasUniversal.residual_congr goal)]

/-- Countermodel property.
Says: the required ontology instance cannot exist under any goal blank assignment.
Does not say: this absence persists in other interpretations. -/
private theorem omitted {M : Family} (lit : WfLiteral → U M) (f : Rename.Change)
    (ok : ys.any header = true) :
    ¬ GraphDen.Satisfies (Rename.rename (NoOntology.interp lit) f) (.ofList ys) := by
  obtain ⟨⟨s,q,obj⟩,mem,hit⟩ := List.any_eq_true.mp ok
  simp only [header,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨rfl,rfl⟩ := hit
  rintro ⟨a,holds⟩
  exact NoOntology.no_ontology lit
    (denotSubject (Rename.rename (NoOntology.interp lit) f) a s) (holds _ mem)

variable {o : JointDatatypes.Options}

/-- Non-entailment.
Says: success gives a countermodel for any supported syntax admitting the premise.
Does not say: every premise lacking a header admits such a model. -/
theorem nonentailment_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨need,_⟩,_⟩,_⟩,_⟩,found⟩,_⟩ := ok
  obtain ⟨plan,hit⟩ := Option.isSome_iff_exists.mp found
  let b := NoOntology.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := (b.carrier (NoOntology.laws o pair iri tag r _ _ b multiple)).complete
  obtain ⟨_,model,sat⟩ := BasisAssignment.witness b plan base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well
    (AliasSearch.holdsExtended base.tables hx (accepted hit))
  intro entails
  have result := entails _ _ _ _ _ model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hy _)).mp result).2
  rw [project_resource] at sol
  exact omitted _ plan.change need sol

/-- Non-entailment on the joint datatype map.
Says: success refutes entailment at both RDF readings and either tuple option.
Does not say: the accepted syntax is an exact implementation of RFC 3987. -/
theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have safe : xs.all AliasInput.names = true := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.1.1.2
  exact nonentailment_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx safe) hy ok

/-- Independent consistency witness.
Says: the entire goal has a model for any supported syntax admitting it.
Does not say: that model also refutes entailment. -/
theorem goal_consistent_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hy : resourceOnly ys = true) (well : (graph2004 ys hy).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs ys = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 ys hy) := by
  obtain ⟨plan,hit⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ok).2
  let b := Model.Expanded.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := (b.carrier (Model.Expanded.laws o pair iri tag r _ _ b multiple)).complete
  have rest := AliasSearch.holdsExtended base.tables (AliasUniversal.resource hy) (accepted hit)
  obtain ⟨_,sat⟩ := BasisAssignment.witness b plan base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hy well
    (AliasUniversal.restore _ _ _ rest)
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

/-- Consistency on the joint datatype map.
Says: the whole goal including its header has an independent model.
Does not say: the header holds universally. -/
theorem goal_consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 ys hy) := by
  have safe : ys.all AliasInput.names = true := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.1.2
  exact goal_consistent_valid pair AliasJoint.vocabulary hy
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hy safe) ok

#print axioms accepted
#print axioms choose_congr
#print axioms check_congr
#print axioms omitted
#print axioms nonentailment_valid
#print axioms nonentailment
#print axioms goal_consistent_valid
#print axioms goal_consistent
end L4Factoidal.OWL.RdfBased.NoOntologyCounter
