/-
RDF 1.1 Semantics §§8–9, 25 February 2014.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/

Relate the two finite closure computations to Spec11. The claim is about
the graph emitted by the closure on RDF 1.1 input. The existential
generalisation before closure, clash checks and value-sensitive matcher
have separate obligations.
-/
import L4Factoidal.RDF.Edition
import L4Factoidal.RDF.Spec11Finite
import L4Factoidal.RDFS.ContainerSlice
import L4Factoidal.RDFS.FullClosureTheorems

namespace L4Factoidal.RDF.Edition
open L4Factoidal.RDFS Spec11

/-- The finite RDF 1.1 property names and nil axiom, with only the
chosen members of the infinite family. -/
theorem rdfSeeds11_eq (cmps : List WfIri) :
    rdfSeeds11 cmps =
      ([rdfType, rdfSubject, rdfPredicate, rdfObject, rdfFirst, rdfRest, rdfValue].map
        (fun p => iriTriple p rdfType rdfProperty) ++ [iriTriple rdfNil rdfType rdfList]) ++
          cmps.map (fun c => iriTriple c rdfType rdfProperty) := rfl

/-- The engine's fixed RDFS 1.1 rows denote precisely the graph in §9. -/
theorem schemaSeeds11_eq : GraphDen.ofList schemaSeeds11 = schemaAxioms := rfl

private theorem rdfSeeds11_iris (cmps : List WfIri) :
    ∀ t ∈ rdfSeeds11 cmps, ∃ x, t.o = .iri x := by
  intro t ht
  rw [rdfSeeds11_eq, List.mem_append, List.mem_append, List.mem_singleton] at ht
  rcases ht with (h | rfl) | h
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, rfl⟩

private theorem rdfsSeeds11_iris (K cmps : List WfIri) :
    ∀ t ∈ rdfsSeeds11 K cmps, ∃ x, t.o = .iri x := by
  intro t ht
  simp only [rdfsSeeds11, List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · exact rdfSeeds11_iris cmps t h
  · have ok : schemaSeeds11.all (fun t => t.o matches .iri _) = true := by decide
    have hx := List.all_eq_true.mp ok t h
    cases he : t.o <;> rw [he] at hx <;> first | contradiction | exact ⟨_, rfl⟩
  · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, rfl⟩

/-- A new object is either an IRI, a blank node or an existing object.
This simultaneously preserves the syntax restriction and definedness
of every literal. No total literal interpretation is assumed. -/
private theorem derives_objects {P : Term → Prop}
    (iri : ∀ x, P (.iri x)) (blank : ∀ b, P (.bnode b))
    {seed : Graph} (hs : ∀ t ∈ seed, P t.o)
    {t : Triple} (h : DerivesFull [] seed t) : P t.o := by
  have subj (s : Subject) : P s.toTerm := by
    cases s
    · exact iri _
    · exact blank _
  induction h with
  | base h => exact hs _ h
  | axiomatic h => contradiction
  | rdfD2 | rdfs4a | rdfs4b | rdfs8 | rdfs12 | rdfs13 => exact iri _
  | rdfs2 _ _ ih _ | rdfs3 _ _ _ ih _ => exact ih
  | rdfs5 _ _ _ _ ih | rdfs7 _ _ _ ih | rdfs9 _ _ _ _ ih | rdfs11 _ _ _ _ ih => exact ih
  | rdfs6 | rdfs10 => exact subj _

private theorem rdfClosure11_objects {P : Term → Prop} (iri : ∀ x, P (.iri x))
    (cmps : List WfIri) {g : Graph} (hg : ∀ t ∈ g, P t.o) :
    ∀ t ∈ rdfClosure11 cmps g, P t.o := by
  intro t ht
  rcases mem_addAll_cases _ _ ht with h | h
  · rcases mem_addAll_cases _ _ h with h | h
    · exact hg _ h
    · obtain ⟨d, hd⟩ := rdfSeeds11_iris cmps t h
      rw [hd]
      exact iri _
  · obtain ⟨_, _, ht⟩ := List.mem_flatMap.mp h
    obtain rfl := List.mem_singleton.mp ht
    exact iri _

private theorem rdfsClosure11_objects {P : Term → Prop} (iri : ∀ x, P (.iri x))
    (blank : ∀ b, P (.bnode b)) (K cmps : List WfIri)
    {g : Graph} (hg : ∀ t ∈ g, P t.o) :
    ∀ t ∈ rdfsClosure11 K cmps g, P t.o := by
  intro t ht
  unfold rdfsClosure11 at ht
  refine derives_objects iri blank ?_ (fullClosureLoop_sound [] _ _ ht)
  intro u hu
  rcases mem_addAll_cases _ _ hu with h | h
  · exact hg _ h
  · obtain ⟨d, hd⟩ := rdfsSeeds11_iris K cmps u h
    rw [hd]
    exact iri _

theorem rdfClosure11_syntax (cmps : List WfIri) {g : Graph} (ok : g.isRdf11 = true) :
    (rdfClosure11 cmps g).isRdf11 = true := by
  rw [Graph.isRdf11, List.all_eq_true]
  exact rdfClosure11_objects (P := fun x => x.isRdf11 = true) (fun _ => rfl) cmps
    (List.all_eq_true.mp ok)

theorem rdfsClosure11_syntax (K cmps : List WfIri) {g : Graph} (ok : g.isRdf11 = true) :
    (rdfsClosure11 K cmps g).isRdf11 = true := by
  rw [Graph.isRdf11, List.all_eq_true]
  exact rdfsClosure11_objects (P := fun x => x.isRdf11 = true) (fun _ => rfl) (fun _ => rfl)
    K cmps (List.all_eq_true.mp ok)

variable {D : DatatypeMap} {i : DModel D} {a : BnodeAssignment i.idom}

private theorem rdfSeeds11_hold (hi : Rdf i) {cmps : List WfIri}
    (members : ∀ c ∈ cmps, IsRdfMemberIri c) :
    GraphDen.HoldsAll i.toInterp a (.ofList (rdfSeeds11 cmps)) := by
  intro t ht
  rw [GraphDen.mem_ofList, rdfSeeds11_eq, List.mem_append, List.mem_append, List.mem_singleton] at ht
  rcases ht with (h | rfl) | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact hi.properties p hp
  · exact hi.nilList
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact hi.container p (members p hp)

private theorem rdfsSeeds11_hold (hi : Rdfs i) {K cmps : List WfIri}
    (known : ∀ d ∈ K, D.recognises d) (members : ∀ c ∈ cmps, IsRdfMemberIri c) :
    GraphDen.HoldsAll i.toInterp a (.ofList (rdfsSeeds11 K cmps)) := by
  intro t ht
  simp only [GraphDen.mem_ofList, rdfsSeeds11, List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · exact rdfSeeds11_hold hi.toRdf members t h
  · have hm : t ∈ GraphDen.ofList schemaSeeds11 := h
    rw [schemaSeeds11_eq] at hm
    exact hi.finite a t hm
  · obtain ⟨c, hc, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨typed, dom, ran⟩ := hi.members c (members c hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact typed
    · exact dom
    · exact ran
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact hi.datatype d (known d hd)

private theorem addAll_hold {g rows : Graph}
    (hg : GraphDen.HoldsAll i.toInterp a (.ofList g))
    (hs : GraphDen.HoldsAll i.toInterp a (.ofList rows)) :
    GraphDen.HoldsAll i.toInterp a (.ofList (addAll g rows)) := by
  intro t ht
  exact (mem_addAll_cases rows g ht).elim (hg t) (hs t)

/-- The inference rows use only the conditions of the dated semantics.
In particular this induction assumes no rdf:reifies or rdfs:Proposition
axioms, even at the point where RDFS range is applied. -/
private theorem derives_hold (hi : Rdfs i) {seed : Graph}
    (hs : GraphDen.HoldsAll i.toInterp a (.ofList seed))
    {t : Triple} (h : DerivesFull [] seed t) : TripleHolds i.toInterp a t := by
  have subj (s : Subject) : denotTerm i.toInterp a s.toTerm = denotSubject i.toInterp a s := by
    cases s <;> rfl
  induction h with
  | base h => exact hs _ h
  | axiomatic h => contradiction
  | rdfD2 _ h => exact hi.property _ _ _ h
  | rdfs2 _ _ hd ht => exact hi.domain _ _ _ _ hd ht
  | rdfs3 _ _ he hd ht =>
      simp only [TripleHolds, denot_toSubject? i.toInterp a he]
      exact hi.range _ _ _ _ hd ht
  | rdfs4a | rdfs4b => exact hi.resource _
  | rdfs5 _ he _ h₁ h₂ =>
      simp only [TripleHolds] at h₁
      rw [← denot_toSubject? i.toInterp a he] at h₁
      exact hi.subPropTrans _ _ _ h₁ h₂
  | rdfs6 _ h =>
      simp only [TripleHolds, subj]
      exact hi.subPropRefl _ h
  | rdfs7 _ _ hd ht => exact (hi.subProp _ _ hd).2.2 _ _ ht
  | rdfs8 _ h => exact hi.classResource _ h
  | rdfs9 _ he _ ht hd =>
      simp only [TripleHolds] at ht
      rw [← denot_toSubject? i.toInterp a he] at ht
      exact (hi.subClass _ _ hd).2.2 _ ht
  | rdfs10 _ h =>
      simp only [TripleHolds, subj]
      exact hi.subClassRefl _ h
  | rdfs11 _ he _ h₁ h₂ =>
      simp only [TripleHolds] at h₁
      rw [← denot_toSubject? i.toInterp a he] at h₁
      exact hi.subClassTrans _ _ _ h₁ h₂
  | rdfs12 _ h => exact hi.member _ h
  | rdfs13 _ h => exact hi.literal _ h

/-- RDF, §8. The finite closure is a semantic consequence of the input.
The container membership names may come from any graph sample. -/
theorem rdfClosure11_sound (D : DatatypeMap) (sample : Graph)
    {g : Graph} (ok : g.isRdf11 = true) :
    Entails D Rdf (Graph11.ofList g ok)
      (Graph11.ofList _ (rdfClosure11_syntax (cmpSlice sample) ok)) := by
  rintro i hi ⟨a, hg⟩
  have hs := addAll_hold (i := i) (g := g) (a := a) (fun t h => (hg t h).2)
    (rdfSeeds11_hold hi (cmpSlice_member sample))
  refine ⟨a, fun t ht => ⟨?_, ?_⟩⟩
  · exact rdfClosure11_objects (P := Defined D) (fun _ => True.intro)
      (cmpSlice sample) (g := g) (fun t h => (hg t h).1) t ht
  · change t ∈ rdfClosure11 _ g at ht
    rcases mem_addAll_cases _ _ ht with h | h
    · exact hs t h
    · obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp h
      obtain rfl := List.mem_singleton.mp he
      exact hi.property _ _ _ (hs u hu)

/-- RDFS, §9. The executable closure may seed any subset of the
recognised datatypes and any sample of container names. This proves
soundness independently of the saturation budget, without a claim of
completeness for general RDF or RDFS entailment. -/
theorem rdfsClosure11_sound {K : List WfIri} (known : ∀ d ∈ K, D.recognises d)
    (sample : Graph) {g : Graph} (ok : g.isRdf11 = true) :
    Entails D Rdfs (Graph11.ofList g ok)
      (Graph11.ofList _ (rdfsClosure11_syntax K (cmpSlice sample) ok)) := by
  rintro i hi ⟨a, hg⟩
  have hs := addAll_hold (i := i) (g := g) (a := a) (fun t h => (hg t h).2)
    (rdfsSeeds11_hold hi known (cmpSlice_member sample))
  refine ⟨a, fun t ht => ⟨?_, ?_⟩⟩
  · exact rdfsClosure11_objects (P := Defined D) (fun _ => True.intro) (fun _ => True.intro)
      K (cmpSlice sample) (g := g) (fun t h => (hg t h).1) t ht
  · change t ∈ rdfsClosure11 K (cmpSlice sample) g at ht
    unfold rdfsClosure11 at ht
    exact derives_hold hi hs (fullClosureLoop_sound [] _ _ ht)

private theorem recognised_add {K : List WfIri} (known : ∀ d ∈ K, D.recognises d)
    {x : WfIri} (hx : D.recognises x) :
    ∀ d ∈ (if K.contains x then K else K ++ [x]), D.recognises d := by
  split
  · exact known
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact known d h
    · exact List.mem_singleton.mp h ▸ hx

/-- The exact RDFS 1.1 call made by the query harness, before evaluation
of a query on the resulting graph. Only the user-supplied datatype names
require a recognition hypothesis. §8 supplies the mandatory pair. -/
theorem closure11_rdfs_sound {K : List WfIri} (known : ∀ d ∈ K, D.recognises d)
    {g : Graph} (ok : g.isRdf11 = true) :
    ∃ out : Graph11,
      out.val = GraphDen.ofList (closure .v11 .rdfs (datatypes .v11 .rdfs K) (cmpSlice g) g) ∧
      Entails D Rdfs (Graph11.ofList g ok) out := by
  simp only [closure]
  refine ⟨Graph11.ofList _ (rdfsClosure11_syntax (datatypes .v11 .rdfs K) (cmpSlice g) ok), rfl, ?_⟩
  intro i hi hg
  have known' : ∀ d ∈ datatypes .v11 .rdfs K, D.recognises d :=
    recognised_add (recognised_add known hi.string) hi.lang
  exact rdfsClosure11_sound known' g ok i hi hg

/-- The additional resource typings for IRIs found in the conclusion
hold under the very same assignment as the original graph. -/
theorem premise11_sound {g : Graph} (h : Graph) (ok : g.isRdf11 = true) :
    ∃ out : Graph11, out.val = GraphDen.ofList (premise .rdfs g h) ∧
      Entails D Rdfs (Graph11.ofList g ok) out := by
  have syn : (premise .rdfs g h).isRdf11 = true := by
    apply (graph11_iff _).mp
    intro t ht
    rcases mem_addAll_cases _ _ ht with old | seed
    · exact (graph11_iff g).mpr ok t old
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp seed
      trivial
  refine ⟨Graph11.ofList _ syn, rfl, ?_⟩
  rintro i hi ⟨a, sat⟩
  refine ⟨a, fun t ht => ?_⟩
  rcases mem_addAll_cases _ _ ht with old | seed
  · exact sat t old
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp seed
    exact ⟨trivial, hi.resource (i.iIri x)⟩

#print axioms premise11_sound
#print axioms closure11_rdfs_sound
#print axioms schemaSeeds11_eq
#print axioms rdfClosure11_sound
#print axioms rdfsClosure11_sound

end L4Factoidal.RDF.Edition
