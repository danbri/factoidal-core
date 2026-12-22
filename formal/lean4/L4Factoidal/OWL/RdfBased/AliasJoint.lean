/-
Resource-only certificates for OWL 2 RDF-Based Semantics (2012),
Definitions 4.1–4.5, at the shared 33-name datatype map.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Only the input name tests are shared with the substitute-map client.
The model-existence proof uses the joint map at the same RDF reading
and tuple option. The external syntax can be supplied per graph.
-/
import L4Factoidal.OWL.RdfBased.AliasReduction
import L4Factoidal.OWL.RdfBased.AliasInput
import L4Factoidal.OWL.RdfBased.Model.Expanded.Existence

namespace L4Factoidal.OWL.RdfBased.AliasJoint
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck
open AliasInput (names valid)
open JointDatatypes (rdf)
open Model.Expanded (XmlPair IncludesVocabulary)

/-- The alias assignment may reassign rdf:first. Ensure that no
position in the premise mentions this name. -/
def check (xs : List Triple) : Bool :=
  xs.all names && xs.all FirstOmission.absent && (AliasSearch.find xs).isSome

def counter (xs ys : List Triple) : Bool :=
  check xs && ys.all names && FirstOmission.check xs ys

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.all_eq_true,same,AliasSearch.find_congr same]

theorem counter_congr {xs xs' ys ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    counter xs ys = counter xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,Bool.and_eq_true,List.all_eq_true,check_congr source,goal,
    FirstOmission.check_congr source goal]

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool} {xs ys : List Triple}

theorem consistent_valid
    (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨_,absent⟩,found⟩ := ok
  obtain ⟨plan,hit⟩ := Option.isSome_iff_exists.mp found
  exact (AliasReduction.consistent_iff (D := rdf o iri tag r)
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1)
    multiple hx well absent hit).mpr
    (Model.Expanded.consistent o pair iri tag r accept multiple)

theorem nonentailment_valid
    (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  simp only [counter,check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,_⟩,found⟩,_⟩,conflict⟩ := ok
  obtain ⟨plan,hit⟩ := Option.isSome_iff_exists.mp found
  exact (AliasReduction.nonentailment_iff (D := rdf o iri tag r)
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1)
    multiple hx hy well
    conflict hit).mpr
    (Model.Expanded.consistent o pair iri tag r accept multiple)

/-- A concrete choice for catalogue replay. No claim that this is
exactly the language of RFC 3987 is needed for the model theorem. -/
def admitted (u : WfIri) := Model.Toy.absolute u ∨ isAbsoluteIri u.val = true

theorem vocabulary : IncludesVocabulary admitted := fun u h => .inl (Model.Toy.absolute_of_mem u h)

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o admitted tag r) multiple (· = graph2004 xs hx) := by
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact consistent_valid pair vocabulary hx
    (valid (σ := (rdf o admitted tag r).syntaxRules) (fun _ h => .inr h) hx safe) ok

theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (rdf o admitted tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have hit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1
  exact nonentailment_valid pair vocabulary hx
    (valid (σ := (rdf o admitted tag r).syntaxRules) (fun _ h => .inr h) hx safe) hy ok

#print axioms consistent_valid
#print axioms nonentailment_valid
#print axioms check_congr
#print axioms counter_congr
#print axioms consistent
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.AliasJoint
