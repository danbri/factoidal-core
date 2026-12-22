/-
A sufficient test for OWL 2 RDF-Based consistency, Definition 4.4.
The finite search proposes one renaming and one blank assignment.
All statements are validated in the same interpretation.
-/
import L4Factoidal.OWL.RdfBased.AdditionalFacts
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.AdditionalModelCheck
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck
open AliasUniversal (residual)
open Model.Expanded (XmlPair IncludesVocabulary)
open JointDatatypes (rdf)
open AdditionalFacts (facts)

private def extra : List WfIri := [VocabularyTables.owlTopObjectProperty]

/-- A protected predicate will keep its IRI. Skip the search when
the model facts contain no triples at that predicate. -/
private def possible (t : Triple) : Bool :=
  t.p != RL.owlOnProperty && (!Rename.keep t.p || facts.any fun u => u.p == t.p)

def check (xs : List Triple) : Bool :=
  resourceOnly xs && xs.all FirstOmission.absent && xs.all possible && xs.all AliasInput.names &&
  (AliasSearch.findIn facts extra (residual xs)).isSome

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.all_eq_true,same,Legacy.resource_congr same,
    AliasSearch.findIn_congr facts extra (AliasUniversal.residual_congr same)]

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,absent⟩,_⟩,_⟩,found⟩ := ok
  obtain ⟨plan,hit⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨p,base⟩ := Model.Expanded.interpretation o pair iri tag r accept
    (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  have rest := AliasSearch.holdsOfFacts (plan := plan) (AliasUniversal.resource hx)
    (AdditionalFacts.sound _ base.tables _) (AliasSearch.acceptedIn hit)
  exact AliasReduction.of_assignment (plan := plan) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well absent
    (AliasUniversal.restore _ _ _ rest)

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) := by
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  exact consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx safe) ok

#print axioms check_congr
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.AdditionalModelCheck
