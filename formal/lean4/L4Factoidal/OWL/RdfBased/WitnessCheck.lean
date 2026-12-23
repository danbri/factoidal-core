/-
Finite client of RDF existential satisfaction and the OWL RDF-Based
laws. Select one substitution for the whole conclusion, instantiate
each goal, then check each instance against the premise. Failure to
find a suitable substitution leaves the question open.
-/
import L4Factoidal.RDF.EntailmentSimpleSpec
import L4Factoidal.RDF.Interpolation
import L4Factoidal.OWL.RdfBased.LawSearch

namespace L4Factoidal.OWL.RdfBased.WitnessCheck
open L4Factoidal.RDF SharedRestrictionCheck

/-- Candidate selection uses named endpoints. Prefer an incoming edge
over a type, which may have many witnesses. Only the final check of
all instantiated triples can justify a choice. -/
private def choose (xs ys : List Triple) (b : BNodeId) : Term :=
  let incoming := ys.findSome? fun t =>
    match t.s, t.o with
    | .iri u, .bnode c =>
      if b = c then (xs.find? fun r => r.s == .iri u && r.p == t.p).map Triple.o
      else none
    | _, _ => none
  let outgoing := ys.findSome? fun t =>
    match t.s, t.o with
    | .bnode c, .iri u =>
      if b = c then (xs.find? fun r => r.o == .iri u && r.p == t.p).map (subjTerm ·.s)
      else none
    | _, _ => none
  (incoming.orElse fun _ => outgoing).getD (.bnode b)

def verified (laws : List ResourceLaw.Law) (xs : List Triple) (σ : BnodeSubst)
    (t : Triple) : Bool :=
  Legacy.inScope xs t &&
    match Triple.instance? σ t with
    | none => false
    | some u => decide (u ∈ xs) || laws.any (ResourceLaw.applies xs u)

def check (laws : List ResourceLaw.Law) (xs ys : List Triple) : Bool :=
  resourceOnly xs && resourceOnly ys &&
  ys.all (verified laws xs (choose (Legacy.ordered xs) (Legacy.ordered ys)))

variable {xs ys xs' ys' : List Triple} {laws : List ResourceLaw.Law}

theorem check_congr (laws : List ResourceLaw.Law)
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check laws xs ys = check laws xs' ys' := by
  unfold check
  rw [←Legacy.resource_congr source, ←Legacy.resource_congr target]
  by_cases hx : resourceOnly xs = true
  · by_cases hy : resourceOnly ys = true
    · rw [Legacy.ordered_congr source hx, Legacy.ordered_congr target hy]
      have same : verified laws xs = verified laws xs' := by
        funext σ t
        unfold verified
        rw [Legacy.scope_congr source]
        split
        · rfl
        · rename_i u _
          have eq : ResourceLaw.applies xs u = ResourceLaw.applies xs' u := by
            funext law
            unfold ResourceLaw.applies
            rw [ResourceLaw.body_congr source]
          simp only [eq,source]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,List.all_eq_true,target,same]
    · simp [hy]
  · simp [hx]

/-- This works for any proposed substitution. The proof composes it
with the premise assignment using the RDF interpolation lemma. -/
theorem verified_sound {i : RDF.Interp} {p : Parameters i} {α : BnodeAssignment i.idom}
    {σ : BnodeSubst} {t : Triple} (tables : SemanticTables i p)
    (holds : GraphDen.HoldsAll i α (.ofList xs)) (ok : verified laws xs σ t = true) :
    TripleHolds i (composedAssignment i α σ) t := by
  unfold verified at ok
  have hit := (Bool.and_eq_true_iff.mp ok).2
  split at hit
  · contradiction
  · rename_i u inst
    apply subst_triple_holds i α σ ((tripleInst_iff σ t u).mpr inst)
    rcases Bool.or_eq_true_iff.mp hit with mem | found
    · exact holds u (show u ∈ xs from of_decide_eq_true mem)
    · obtain ⟨law,_,valid⟩ := List.any_eq_true.mp found
      exact ResourceLaw.applies_sound tables holds valid

/-- The same assignment satisfies every goal. The input may include
derived facts as long as they all hold under a single assignment. -/
theorem check_holds {i : RDF.Interp} {p : Parameters i} {α : BnodeAssignment i.idom}
    (tables : SemanticTables i p) (holds : GraphDen.HoldsAll i α (.ofList xs))
    (ok : check laws xs ys = true) : GraphDen.Satisfies i (.ofList ys) := by
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  exact ⟨_,fun t ht => verified_sound tables holds (all t ht)⟩

/-- An external client can provide a candidate directly. The entailment
proof depends on verification alone, independently of how it was found. -/
theorem verified_entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {σ : BnodeSubst} (ok : ys.all (verified laws xs σ) = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  rintro v i l p e sem sat _ rfl
  have rdf := sem.rdf.toRdfs
  obtain ⟨cover,model⟩ := (rdf.toRdf.satisfies_project (compatible_resource hx l)).mp (sat _ rfl)
  apply (rdf.toRdf.satisfies_project (compatible_resource hy l)).mpr
  have all := List.all_eq_true.mp ok
  refine ⟨Legacy.covered cover rdf sem.names ?_,?_⟩
  · exact fun t ht => (Bool.and_eq_true_iff.mp (all t ht)).1
  · rw [project_resource] at model ⊢
    obtain ⟨α,holds⟩ := model
    exact ⟨_,fun t ht => verified_sound sem.tables holds (all t ht)⟩

theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (ok : check laws xs ys = true) (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) :=
  verified_entails D multiple (Bool.and_eq_true_iff.mp ok).2 hx hy

#print axioms check_congr
#print axioms check_holds
#print axioms verified_entails
#print axioms verified_sound
#print axioms entails

end L4Factoidal.OWL.RdfBased.WitnessCheck
