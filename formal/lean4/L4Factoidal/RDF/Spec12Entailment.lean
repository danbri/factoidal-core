/-
RDF 1.2 Semantics §§8–9, Candidate Recommendation Draft 10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

Positive answers from the edition-aware API with the three mandatory
datatypes. All stages of the actual call contribute to the proof. This
does not establish completeness or cover additional datatype maps.
-/
import L4Factoidal.RDF.Spec12Generalize
import L4Factoidal.RDF.Spec12Closure
import L4Factoidal.RDF.Spec12Clash
import L4Factoidal.RDF.Spec12Match

namespace L4Factoidal.RDF.Spec12
open L4Factoidal.RDFS Witness

/-- §8. Every property is also a resource. Thus IS can be used for
resource typing even when Model.name supplies the IP alternative. -/
theorem Rdf.name_resource {M : DatatypeMap} {i : DModel M} (hi : Rdf i) (x : WfIri) :
    i.IR (i.IS x) :=
  (i.name x).elim id fun property => (i.extension ((hi.property _).mp property)).1

theorem premise_sound {M : DatatypeMap} (g h : Graph) :
    EntailsUnder M Rdfs (.ofList g) (.ofList (Edition.premise .rdfs g h)) := by
  rintro i hi ⟨a, sat⟩
  refine ⟨a, fun t ht => ?_⟩
  rcases mem_addAll_cases _ _ ht with old | seed
  · exact sat t old
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp seed
    exact ⟨_, rfl, (hi.resource _).mpr (hi.toRdf.name_resource x)⟩

private def prepared (r : Regime) (g sample : Graph) : Graph :=
  r.closure mandatory (cmpSlice sample) (r.generalize mandatory g)

private theorem prepared_inconsistent (r : Regime) (g : Graph) :
    regimeInconsistent r mandatory g = r.inconsistent mandatory (prepared r g g) := rfl

private theorem prepared_entails (r : Regime) (g h : Graph) :
    regimeEntails r mandatory g h =
      (r.inconsistent mandatory (prepared r g (g ++ h)) ||
       entailsWith (r.literalEq mandatory) (r.bindable mandatory) (prepared r g (g ++ h)) h) := rfl

private theorem rdf_prepare (g sample : Graph) :
    EntailsUnder strings Rdf (.ofList g) (.ofList (prepared .rdf g sample)) := by
  intro i hi hg
  exact rdfClosure_sound mandatory_known _ sample i hi
    (generalize_rdf_entails mandatory_known i hi hg)

private theorem rdfs_prepare (g sample : Graph) :
    EntailsUnder strings Rdfs (.ofList g) (.ofList (prepared .rdfs g sample)) := by
  intro i hi hg
  exact rdfsClosure_sound mandatory_known _ sample i hi
    (generalize_rdfs_entails mandatory_known i hi hg)

private theorem rdfs_reject {c : Graph} (bad : Regime.rdfs.inconsistent mandatory c = true)
    (i : DModel strings) (hi : Rdfs i) : ¬ Satisfies i.toModel (.ofList c) := by
  rcases Bool.or_eq_true_iff.mp bad with ill | clash
  · exact illFormed_unsat ill i
  · exact rangeClash_unsat clash i hi

theorem rdf_inconsistent {g : Graph}
    (yes : Edition.inconsistent? .v12 .rdf [] g = some true) :
    ¬ ∃ i : DModel strings, Rdf i ∧ Satisfies i.toModel (.ofList g) := by
  rw [Edition.inconsistent12, Option.some.injEq] at yes
  rintro ⟨i, hi, hg⟩
  exact illFormed_unsat yes i (rdf_prepare g g i hi hg)

theorem rdfs_inconsistent {g : Graph}
    (yes : Edition.inconsistent? .v12 .rdfs [] g = some true) :
    ¬ ∃ i : DModel strings, Rdfs i ∧ Satisfies i.toModel (.ofList g) := by
  rw [Edition.inconsistent12, Option.some.injEq,
    show Edition.datatypes .v12 .rdfs [] = mandatory from rfl, prepared_inconsistent] at yes
  rintro ⟨i, hi, hg⟩
  exact rdfs_reject yes i hi (rdfs_prepare g g i hi hg)

theorem rdf_entails {g h : Graph} (yes : Edition.entails? .v12 .rdf [] g h = some true) :
    EntailsUnder strings Rdf (.ofList g) (.ofList h) := by
  rw [Edition.entails12, Option.some.injEq] at yes
  intro i hi hg
  have sat := rdf_prepare g (g ++ h) i hi hg
  rcases Bool.or_eq_true_iff.mp yes with bad | cert
  · exact False.elim (illFormed_unsat bad i sat)
  · exact match_entails cert i.toModel sat

theorem rdfs_entails {g h : Graph} (yes : Edition.entails? .v12 .rdfs [] g h = some true) :
    EntailsUnder strings Rdfs (.ofList g) (.ofList h) := by
  rw [Edition.entails12, Option.some.injEq,
    show Edition.datatypes .v12 .rdfs [] = mandatory from rfl, prepared_entails] at yes
  intro i hi hg
  let g' := Edition.premise .rdfs g h
  have sat := rdfs_prepare g' (g' ++ h) i hi (premise_sound g h i hi hg)
  rcases Bool.or_eq_true_iff.mp yes with bad | cert
  · exact False.elim (rdfs_reject bad i hi sat)
  · exact match_entails cert i.toModel sat

#print axioms premise_sound
#print axioms rdf_inconsistent
#print axioms rdfs_inconsistent
#print axioms rdf_entails
#print axioms rdfs_entails

end L4Factoidal.RDF.Spec12
