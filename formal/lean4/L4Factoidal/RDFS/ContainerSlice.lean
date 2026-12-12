/-
RDF 1.1 Semantics §§8–9 (with the RDF 1.2 seed rows).
For each triple in a finite vocabulary sample, the finite axiom tables
agree exactly with the declarative infinite families. In particular, use
the premise and goal together as the sample in a graph entailment check.
This result is about axiom membership, not completeness of rule saturation.
-/
import L4Factoidal.RDFS.FullClosure
import L4Factoidal.RDF.EntailmentRdfsSpec

namespace L4Factoidal.RDFS

open L4Factoidal.RDF

/-- Invariant. Says: a singleton contribution belongs to the family.
Does not say: a slice has no duplicate IRIs. -/
theorem cmpOfIri_member {i c : WfIri} (h : c ∈ cmpOfIri i) : IsRdfMemberIri c := by
  unfold cmpOfIri at h
  split at h
  · rename_i hc
    have : c = i := by simpa using h
    subst this
    exact (isContainerMembershipIri_iff _).mp hc
  · cases h

/-- Invariant. Says: subject contributions are family members.
Does not say: all members occur as subjects. -/
theorem cmpOfSubject_member {s : Subject} {c : WfIri} (h : c ∈ cmpOfSubject s) :
    IsRdfMemberIri c := by
  cases s with
  | iri i => exact cmpOfIri_member h
  | bnode _ => cases h

/-- Invariant. Says: even nested term contributions belong to the family.
Does not say: the nested triples are asserted. -/
theorem cmpOfTerm_member : ∀ {o : Term} {c : WfIri}, c ∈ cmpOfTerm o → IsRdfMemberIri c
  | .iri i, c, h => cmpOfIri_member h
  | .bnode _, c, h => by cases h
  | .literal _, c, h => by cases h
  | .tripleTerm s p o, c, h => by
    simp only [cmpOfTerm, List.mem_append] at h
    rcases h with (h | h) | h
    · exact cmpOfSubject_member h
    · exact cmpOfIri_member h
    · exact cmpOfTerm_member h

/-- Invariant. Says: deduplication preserves the union with the seed.
Does not say: the seed has no duplicates. -/
theorem foldl_dedupe_mem (l : List WfIri) (init : List WfIri) {c : WfIri} :
    c ∈ l.foldl (fun acc i => if acc.contains i then acc else acc ++ [i]) init ↔
      c ∈ init ∨ c ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.mem_cons]
    split
    · rename_i hx
      have hx' : x ∈ init := List.contains_iff_mem.mp hx
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl hx'
        · exact .inr h
    · simp only [List.mem_append, List.mem_singleton, or_assoc]

/-- Conformance. Says: every IRI in the slice belongs to the lexical family.
Does not say: the slice lists the infinite family. -/
theorem cmpSlice_member (g : Graph) : ∀ c ∈ cmpSlice g, IsRdfMemberIri c := by
  intro c hc
  unfold cmpSlice at hc
  rcases (foldl_dedupe_mem _ _).mp hc with h | h
  · have : c = rdf1 := by simpa using h
    subst this
    refine ⟨"1", by decide, '1', [], rfl, by decide, ?_⟩
    rw [show "1".toList = ['1'] from rfl]
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    decide
  · unfold containerMembershipIn at h
    rcases (foldl_dedupe_mem _ _).mp h with h | h
    · cases h
    · obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp h
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · exact cmpOfSubject_member ht
      · exact cmpOfIri_member ht
      · exact cmpOfTerm_member ht

/-- Invariant. Says: a family member in subject position reaches the slice.
Does not say: the subject occurs in the premise rather than only the goal. -/
theorem cmpSlice_of_subject {g : Graph} {t : Triple} {i : WfIri}
    (ht : t ∈ g) (hs : t.s = .iri i) (hi : IsRdfMemberIri i) : i ∈ cmpSlice g := by
  unfold cmpSlice containerMembershipIn
  apply (foldl_dedupe_mem _ _).mpr
  right
  apply (foldl_dedupe_mem _ _).mpr
  right
  refine List.mem_flatMap.mpr ⟨t, ht, List.mem_append_left _ (List.mem_append_left _ ?_)⟩
  rw [hs]
  simp [cmpOfSubject, cmpOfIri, (isContainerMembershipIri_iff i).mpr hi]

/-- Conformance. Says: RDF seed membership on the sample agrees with the infinite schema.
Does not say: every RDF consequence appears in a finite closure. -/
theorem rdfAxiomatic_slice_iff {g : Graph} {t : Triple} (ht : t ∈ g) :
    t ∈ rdfAxiomaticTriples (cmpSlice g) ↔ RdfAxiomatic t := by
  have seed : rdfAxiomaticTriples (cmpSlice g) = RDF.rdfAxiomaticTriples ++
      (cmpSlice g).map (fun i => iriTriple i rdfType rdfProperty) := rfl
  rw [seed, List.mem_append, RdfAxiomatic]
  apply or_congr_right
  constructor
  · intro hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    exact ⟨i, cmpSlice_member g i hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨i, cmpSlice_of_subject ht rfl hi, rfl⟩

/-- Conformance. Says: RDFS seeds on the sample agree with the infinite schema plus rdfs1.
Does not say: every RDFS consequence appears in a finite closure. -/
theorem rdfsAxiomatic_slice_iff (D : List WfIri) {g : Graph} {t : Triple} (ht : t ∈ g) :
    t ∈ rdfsAxiomaticTriples D (cmpSlice g) ↔
      RdfsAxiomatic t ∨ Rdfs1Derives (fun d => d ∈ D) t := by
  have seed : rdfsAxiomaticTriplesFixed = RDF.rdfsAxiomaticTriples := rfl
  rw [rdfsAxiomaticTriples, seed, List.mem_append, List.mem_append, RdfsAxiomatic]
  refine or_congr (or_congr Iff.rfl ?_) ?_
  · simp only [rdfsContainerAxioms, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, iriTriple]
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨i, cmpSlice_member g i hi, he⟩
    · rintro ⟨i, hi, he⟩
      have hs : t.s = .iri i := by rcases he with rfl | rfl | rfl <;> rfl
      exact ⟨i, cmpSlice_of_subject ht hs hi, he⟩
  · simp only [datatypeAxioms, List.mem_map, iriTriple, Rdfs1Derives, eq_comm]

/-- Conformance. Says: for each goal triple, the RDFS seed table selected
by the premise and goal agrees exactly with the two axiom families and rdfs1.
Does not say: an arbitrary derivation uses only these seeds. -/
theorem goal_seed_iff (D : List WfIri) (premise goal : Graph) {t : Triple} (ht : t ∈ goal) :
    t ∈ axiomaticTriples D (cmpSlice (premise ++ goal)) ↔
      RdfAxiomatic t ∨ RdfsAxiomatic t ∨ Rdfs1Derives (fun d => d ∈ D) t := by
  have h : t ∈ premise ++ goal := List.mem_append_right _ ht
  rw [axiomaticTriples, List.mem_append, rdfAxiomatic_slice_iff h, rdfsAxiomatic_slice_iff D h]

#print axioms goal_seed_iff
#print axioms cmpSlice_member
#print axioms rdfAxiomatic_slice_iff
#print axioms rdfsAxiomatic_slice_iff

end L4Factoidal.RDFS
