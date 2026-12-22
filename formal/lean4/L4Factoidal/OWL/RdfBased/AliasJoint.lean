/-
Resource premise certificates for OWL 2 RDF-Based Semantics (2012),
Definitions 4.1–4.5, at the shared 33-name datatype map.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The joint-map search includes disjointness and universal declarations.
The model-existence proof uses the joint map at the same RDF reading
and tuple option. The external syntax can be supplied per graph.
-/
import L4Factoidal.OWL.RdfBased.AliasReduction
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.AliasUniversal
import L4Factoidal.OWL.RdfBased.Model.Expanded.Existence

namespace L4Factoidal.OWL.RdfBased.AliasJoint
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck
open AliasInput (names valid)
open AliasUniversal (residual)
open JointDatatypes (rdf)
open Model.Expanded (XmlPair IncludesVocabulary)

/-- The alias assignment may reassign rdf:first. Ensure that no
position in the premise mentions this name. -/
def check (xs : List Triple) : Bool :=
  xs.all names && xs.all FirstOmission.absent && (AliasSearch.findExtended (residual xs)).isSome

def counter (xs ys : List Triple) : Bool :=
  check xs && ys.all names && FirstOmission.check xs ys

/-- The conclusion may use literals when a 2004 reading exists.
The proof applies to every reading with this projection. -/
def projectedCounter (xs ys : List Triple) : Bool :=
  check xs && AliasProjection.supported ys && FirstOmission.check xs ys

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.all_eq_true,same,
    AliasSearch.findExtended_congr (AliasUniversal.residual_congr same)]

theorem counter_congr {xs xs' ys ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    counter xs ys = counter xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,Bool.and_eq_true,List.all_eq_true,check_congr source,goal,
    FirstOmission.check_congr source goal]

theorem projectedCounter_congr {xs xs' ys ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    projectedCounter xs ys = projectedCounter xs' ys' := by
  rw [projectedCounter,projectedCounter,check_congr source,AliasProjection.supported_congr goal,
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
  obtain ⟨p,base⟩ := Model.Expanded.interpretation o pair iri tag r accept
    (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  have rest := AliasSearch.holdsExtended base.tables (AliasUniversal.resource hx)
    (AliasSearch.acceptedExtended hit)
  exact AliasReduction.of_assignment (plan := plan) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well absent
    (AliasUniversal.restore _ _ _ rest)

theorem nonentailment_valid
    (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  obtain ⟨checked,conflict⟩ := Bool.and_eq_true_iff.mp ok
  have sat := consistent_valid (tag := tag) (r := r) (multiple := multiple) pair accept hx well
    (Bool.and_eq_true_iff.mp checked).1
  intro ent
  exact FirstOmission.conflict hx hy conflict (FirstOmission.standard
    (D := rdf o iri tag r) (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1))
    multiple ⟨sat,ent⟩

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

/-- Nonvacuous evidence for a projected conclusion. There exists a
reading and none of its possible readings follows from the premise. -/
theorem projected (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : projectedCounter xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList ys →
      ¬ Rdf2004.Entails (rdf o admitted tag r) multiple (· = graph2004 xs hx) (· = g) := by
  obtain ⟨checked,conflict⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨premise,compatible⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨AliasProjection.exists_project compatible,?_⟩
  intro g pg proj ent
  exact FirstOmission.conflict_project hx proj conflict (FirstOmission.standard
    (D := rdf o admitted tag r) (fun _ _ h => ((JointDatatypes.entry o admitted tag r).mp h).1))
    multiple ⟨consistent pair tag r multiple hx premise,ent⟩

/-- Fix the RDF 2004 tag syntax for the accepted projection. The
recovered graph is unique, valid and has a countermodel. -/
theorem recovered (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : projectedCounter xs ys = true) :
    ∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList ys ∧
      (∀ (g' : Graph2004) (pg' : g'.Projectable), g'.project pg' = .ofList ys → g = g') ∧
      g.Valid (rdf o admitted (fun t => AliasProjection.language t = true) r).syntaxRules ∧
      ¬ Rdf2004.Entails (rdf o admitted (fun t => AliasProjection.language t = true) r) multiple
        (· = graph2004 xs hx) (· = g) := by
  obtain ⟨⟨g,pg,eq⟩,all⟩ := projected pair (fun t => AliasProjection.language t = true) r multiple hx ok
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨g,pg,eq,fun _ _ eq' => AliasProjection.unique_project safe eq eq',?_,all g pg eq⟩
  exact AliasProjection.valid_project (σ := (rdf o admitted (fun t => AliasProjection.language t = true) r).syntaxRules)
    (fun _ h => .inr h) (fun _ h => h) safe eq

#print axioms recovered
#print axioms projectedCounter_congr
#print axioms projected
#print axioms consistent_valid
#print axioms nonentailment_valid
#print axioms check_congr
#print axioms counter_congr
#print axioms consistent
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.AliasJoint
