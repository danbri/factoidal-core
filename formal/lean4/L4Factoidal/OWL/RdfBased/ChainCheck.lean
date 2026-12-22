/-
Finite search for instances of OWL 2 RDF-Based Semantics Table 5.11.
One proof step may use a path of any finite length. The default search
covers distinct-cell paths. Cyclic collections can have longer readings,
so declining a goal leaves entailment open.
-/
import L4Factoidal.OWL.RdfBased.ChainLaws
import L4Factoidal.OWL.RdfBased.LawSearch

namespace L4Factoidal.OWL.RdfBased.ChainCheck
open L4Factoidal.RDF RL SharedRestrictionCheck

/-- Search for an instance of a chain law per conclusion triple.
ResourceLaw also accepts triples already present in the premise and
checks vocabulary scope throughout. -/
def checkDepth (depth : Nat) (xs ys : List Triple) : Bool :=
  ResourceLaw.check (ChainLaws.special ++ (List.range depth).map ChainLaws.composition) xs ys

/-- Count each distinct rdf:rest triple once. A finite path with
distinct cells has at most this many steps. -/
private def depth (xs : List Triple) : Nat :=
  (xs.filter fun t => t.p == rdfRest).eraseDups.length

private def mentions (xs : List Triple) : Bool :=
  xs.any fun t => t.p == owlPropertyChainAxiom

def check (xs ys : List Triple) : Bool :=
  (mentions xs || mentions ys) && checkDepth (depth xs) xs ys

variable {xs xs' ys ys' : List Triple}

private theorem unique (ts : List Triple) : ts.eraseDups.Nodup := by
  match ts with
  | [] => simp
  | t :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique (rest.filter fun z => !z == t)⟩
termination_by ts.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem depth_congr (same : ∀ t, t ∈ xs ↔ t ∈ xs') : depth xs = depth xs' := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (unique _) (unique _)).mpr
  intro t
  simp only [List.mem_eraseDups,List.mem_filter,same]

private theorem mentions_congr (same : ∀ t, t ∈ xs ↔ t ∈ xs') :
    mentions xs = mentions xs' := by
  apply Bool.eq_iff_iff.mpr
  simp only [mentions,List.any_eq_true,same]

theorem checkDepth_congr (n : Nat) (source : ∀ t, t ∈ xs ↔ t ∈ xs')
    (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    checkDepth n xs ys = checkDepth n xs' ys' :=
  ResourceLaw.check_congr _ source target

theorem check_congr (source : ∀ t, t ∈ xs ↔ t ∈ xs')
    (target : ∀ t, t ∈ ys ↔ t ∈ ys') : check xs ys = check xs' ys' := by
  unfold check
  rw [mentions_congr source,mentions_congr target,depth_congr source,
    checkDepth_congr _ source target]

/-- The same blank node assignment witnesses the whole projected
conclusion. The result holds for every datatype map and tuple option. -/
theorem entailsDepth {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {n : Nat} (ok : checkDepth n xs ys = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) :=
  ResourceLaw.entails D multiple (laws := ChainLaws.special ++
    (List.range n).map ChainLaws.composition) ok hx hy

theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (ok : check xs ys = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) :=
  entailsDepth D multiple (n := depth xs) (Bool.and_eq_true_iff.mp ok).2 hx hy

#print axioms checkDepth_congr
#print axioms check_congr
#print axioms entailsDepth
#print axioms entails
end L4Factoidal.OWL.RdfBased.ChainCheck
