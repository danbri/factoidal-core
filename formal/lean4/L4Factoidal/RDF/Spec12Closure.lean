/-
RDF 1.2 Semantics §§8–9, W3C Candidate Recommendation Draft, 10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

Soundness of the RDF and RDFS closures on the shared finite graph
representation. The same assignment witnesses every emitted triple.
The result is independent of saturation and of the separate steps that
introduce existential witnesses, check clashes and match the goal.
-/
import L4Factoidal.RDF.Spec12Regimes
import L4Factoidal.RDF.Entailment
import L4Factoidal.RDFS.ContainerSlice
import L4Factoidal.RDFS.FullClosureTheorems

namespace L4Factoidal.RDF.Spec12
open L4Factoidal.RDFS

private theorem subject_value (i : Model) (a : Assignment i) (s : Subject) :
    value i a s.toTerm = some (subject i a s) := by
  cases s <;> rfl

private theorem iri_ext {i : Model} {a : Assignment i} {s : Subject} {p o : WfIri}
    (h : Holds i a ⟨s, p, .iri o⟩) : i.IEXT (i.IS p) (subject i a s) (i.IS o) := by
  obtain ⟨v, hv, he⟩ := h
  obtain rfl := Option.some.inj (show some (i.IS o) = some v from hv)
  exact he

/-- A join on an object used as a subject preserves its denotation.
No totality of IL or IT is needed. -/
private theorem subject_ext {i : Model} {a : Assignment i} {s b : Subject} {p : WfIri}
    {o : Term} (hb : o.toSubject? = some b) (h : Holds i a ⟨s, p, o⟩) :
    i.IEXT (i.IS p) (subject i a s) (subject i a b) := by
  have ho : o = b.toTerm := by
    cases o <;> simp [Term.toSubject?] at hb <;> subst b <;> rfl
  subst o
  obtain ⟨v, hv, he⟩ := h
  obtain rfl := Option.some.inj ((subject_value i a b).symm.trans hv)
  exact he

variable {M : DatatypeMap} {D : List WfIri} {i : DModel M} {a : Assignment i.toModel}

private theorem rdfSeeds_hold (hi : Rdf i) {cmps : List WfIri}
    (members : ∀ c ∈ cmps, IsRdfMemberIri c) :
    ∀ t ∈ RDFS.rdfAxiomaticTriples cmps, Holds i.toModel a t := by
  intro t ht
  change t ∈ RDF.rdfAxiomaticTriples ++ cmps.map (fun c => iriTriple c rdfType rdfProperty) at ht
  rcases List.mem_append.mp ht with h | h
  · exact hi.axioms a t h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact ⟨_, rfl, hi.container c (members c hc)⟩

private theorem rdfsSeeds_hold (hi : Rdfs i) {cmps : List WfIri}
    (known : ∀ d ∈ D, M.recognises d) (members : ∀ c ∈ cmps, IsRdfMemberIri c) :
    ∀ t ∈ axiomaticTriples D cmps, Holds i.toModel a t := by
  intro t ht
  simp only [axiomaticTriples, RDFS.rdfsAxiomaticTriples, List.mem_append] at ht
  rcases ht with h | ((h | h) | h)
  · exact rdfSeeds_hold hi.toRdf members t h
  · exact hi.schema a t h
  · obtain ⟨c, hc, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨typed, dom, ran⟩ := hi.members c (members c hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨_, rfl, typed⟩
    · exact ⟨_, rfl, dom⟩
    · exact ⟨_, rfl, ran⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact ⟨_, rfl, hi.datatype d (known d hd)⟩

private theorem rdfD2_hold (hi : Rdf i) {t : Triple} (h : Holds i.toModel a t) :
    Holds i.toModel a ⟨.iri t.p, rdfType, .iri rdfProperty⟩ := by
  obtain ⟨_, _, he⟩ := h
  exact ⟨_, rfl, (hi.property _).mp (i.extension he).2.1⟩

/-- Every rule of the finite RDFS derivation system preserves truth in
a §9 interpretation when the input and axiom triples hold. -/
theorem Rdfs.derives_hold (hi : Rdfs i) {ax g : Graph}
    (ha : ∀ t ∈ ax, Holds i.toModel a t) (hg : ∀ t ∈ g, Holds i.toModel a t)
    {t : Triple} (h : DerivesFull ax g t) : Holds i.toModel a t := by
  induction h with
  | base h => exact hg _ h
  | axiomatic h => exact ha _ h
  | rdfD2 _ h => exact rdfD2_hold hi.toRdf h
  | rdfs2 _ _ hd ht =>
      obtain ⟨c, hc, dom⟩ := hd
      obtain ⟨_, _, ext⟩ := ht
      exact ⟨c, hc, hi.domain _ _ _ _ dom ext⟩
  | rdfs3 _ _ he hd ht =>
      obtain ⟨c, hc, ran⟩ := hd
      exact ⟨c, hc, hi.range _ _ _ _ ran (subject_ext he ht)⟩
  | rdfs4a _ h =>
      obtain ⟨_, _, ext⟩ := h
      exact ⟨_, rfl, (hi.resource _).mpr (i.extension ext).1⟩
  | rdfs4b _ he h =>
      exact ⟨_, rfl, (hi.resource _).mpr (i.extension (subject_ext he h)).2.2⟩
  | rdfs5 _ he _ h₁ h₂ =>
      obtain ⟨c, hc, ext⟩ := h₂
      exact ⟨c, hc, hi.subPropTrans _ _ _ (subject_ext he h₁) ext⟩
  | rdfs6 _ h =>
      exact ⟨_, subject_value _ _ _, hi.subPropRefl _ ((hi.property _).mpr (iri_ext h))⟩
  | rdfs7 _ _ hd ht =>
      obtain ⟨v, hv, ext⟩ := ht
      exact ⟨v, hv, (hi.subProp _ _ (iri_ext hd)).2.2 _ _ ext⟩
  | rdfs8 _ h => exact ⟨_, rfl, hi.classResource _ (iri_ext h)⟩
  | rdfs9 _ he _ ht hd =>
      obtain ⟨c, hc, ext⟩ := hd
      exact ⟨c, hc, (hi.subClass _ _ ext).2.2 _ (subject_ext he ht)⟩
  | rdfs10 _ h => exact ⟨_, subject_value _ _ _, hi.subClassRefl _ (iri_ext h)⟩
  | rdfs11 _ he _ h₁ h₂ =>
      obtain ⟨c, hc, ext⟩ := h₂
      exact ⟨c, hc, hi.subClassTrans _ _ _ (subject_ext he h₁) ext⟩
  | rdfs12 _ h => exact ⟨_, rfl, hi.member _ (iri_ext h)⟩
  | rdfs13 _ h => exact ⟨_, rfl, hi.literal _ (iri_ext h)⟩

/-- §8. The RDF closure uses only the RDF axioms and rdfD2. The common
datatype parameter is immaterial to this step. The sample graph h can
be chosen independently of the premise g. -/
theorem rdfClosure_sound (_known : ∀ d ∈ D, M.recognises d) (g h : Graph) :
    EntailsUnder M Rdf (GraphDen.ofList g)
      (GraphDen.ofList (Regime.rdf.closure D (cmpSlice h) g)) := by
  rintro i hi ⟨a, hg⟩
  have hs : ∀ t ∈ addAll g (RDFS.rdfAxiomaticTriples (cmpSlice h)), Holds i.toModel a t := by
    intro t ht
    exact (mem_addAll_cases _ _ ht).elim (hg t) (rdfSeeds_hold hi (cmpSlice_member h) t)
  refine ⟨a, ?_⟩
  intro t ht
  change t ∈ rdfClosure (cmpSlice h) g at ht
  rcases mem_addAll_cases _ _ ht with h | h
  · exact hs t h
  · obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp h
    obtain rfl := List.mem_singleton.mp he
    exact rdfD2_hold hi (hs u hu)

/-- §9. The RDFS closure may use any finite subset of the recognised
datatype names and the container membership IRIs sampled from h. -/
theorem rdfsClosure_sound (known : ∀ d ∈ D, M.recognises d) (g h : Graph) :
    EntailsUnder M Rdfs (GraphDen.ofList g)
      (GraphDen.ofList (Regime.rdfs.closure D (cmpSlice h) g)) := by
  rintro i hi ⟨a, hg⟩
  refine ⟨a, fun t ht => ?_⟩
  exact hi.derives_hold (rdfsSeeds_hold hi known (cmpSlice_member h)) hg
    (fullClosure_sound D (cmpSlice h) g ht)

#print axioms Rdfs.derives_hold
#print axioms rdfClosure_sound
#print axioms rdfsClosure_sound

end L4Factoidal.RDF.Spec12
