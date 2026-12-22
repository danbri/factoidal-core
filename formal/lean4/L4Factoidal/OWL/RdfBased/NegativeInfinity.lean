/-
OWL 2 RDF-Based Semantics (2012), Tables 5.3, 5.9 and 5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The negative property assertion conditions already force an infinite
resource domain, independently of datatype spaces, sequence or other
comprehension conditions. This is about the interpretation. The input
graph need not contain even one negative property assertion.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF RL

namespace NegativeInfinity

/-- Only the diagonal witnesses for missing differentFrom edges, their
exclusion of positive edges, and one off-diagonal sameAs witness matter.
No uniqueness of assertion resources is assumed. -/
structure Pattern (i : RDF.Interp) : Prop where
  diagonal : ∀ a, ∃ z, NegativeIndividual i z a (i.iIri owlDifferentFrom) a
  equal : ∀ z a b, NegativeIndividual i z a (i.iIri owlDifferentFrom) b → a = b
  offDiagonal : ∃ z a b, a ≠ b ∧ NegativeIndividual i z a (i.iIri owlSameAs) b

variable {i : RDF.Interp}

/-- The names for equality and inequality must denote distinct resources,
since their relations disagree on a self-pair. This supplies two distinct
individuals without any assumption about the interpretation of other names. -/
theorem of_rows (same : CondSameAsIdentity i)
    (diff : ∀ a b, i.iext (i.iIri owlDifferentFrom) a b ↔ a ≠ b)
    (hs : icext i (i.iIri owlSameAs) (i.iIri RDFS.rdfProperty))
    (hd : icext i (i.iIri owlDifferentFrom) (i.iIri RDFS.rdfProperty))
    (exclude : ∀ z a p b, NegativeIndividual i z a p b → ¬ i.iext p a b)
    (witness : ∀ a p b, icext i p (i.iIri RDFS.rdfProperty) →
      ¬ i.iext p a b → ∃ z, NegativeIndividual i z a p b) : Pattern i where
  diagonal a := witness a _ a hd fun edge => (diff a a).mp edge rfl
  equal z a b h := Classical.byContradiction fun ne =>
    exclude z a _ b h ((diff a b).mpr ne)
  offDiagonal := by
    have ne : i.iIri owlSameAs ≠ i.iIri owlDifferentFrom := by
      intro eq
      have edge := (same i.idomWit i.idomWit).mpr rfl
      rw [eq] at edge
      exact (diff _ _).mp edge rfl
    obtain ⟨z,hz⟩ := witness (i.iIri owlSameAs) _ (i.iIri owlDifferentFrom) hs
      (fun edge => ne ((same _ _).mp edge))
    exact ⟨z,_,_,ne,hz⟩

namespace Pattern
variable (h : Pattern i)
include h

/-- A diagonal witness cannot also assert a negative edge with
different endpoints. All source and target links on z participate in
the same forward condition, even for a different assertion property. -/
theorem endpoints {z a b c p : i.idom}
    (diag : NegativeIndividual i z a (i.iIri owlDifferentFrom) a)
    (other : NegativeIndividual i z b p c) : b = a ∧ a = c :=
  ⟨h.equal z b a ⟨other.1,diag.2⟩,h.equal z a c ⟨diag.1,diag.2.1,other.2.2⟩⟩

/-- Select one diagonal witness per resource. Its endpoints recover
the resource. The extra witness cannot be in the image. -/
theorem proper_injection :
    ∃ (f : i.idom → i.idom) (z a b : i.idom),
      (∀ x, NegativeIndividual i (f x) x (i.iIri owlDifferentFrom) x) ∧
      a ≠ b ∧ NegativeIndividual i z a (i.iIri owlSameAs) b ∧
      (∀ x y, f x = f y → x = y) ∧ (∀ x, f x ≠ z) := by
  let f := fun x => Classical.choose (h.diagonal x)
  have diag (x : i.idom) : NegativeIndividual i (f x) x (i.iIri owlDifferentFrom) x :=
    Classical.choose_spec (h.diagonal x)
  obtain ⟨z,a,b,ne,off⟩ := h.offDiagonal
  refine ⟨f,z,a,b,diag,ne,off,?_,?_⟩
  · intro x y eq
    have dx := diag x
    rw [eq] at dx
    exact (h.endpoints dx (diag y)).2
  · intro x eq
    have dx := diag x
    rw [eq] at dx
    obtain ⟨ax,xb⟩ := h.endpoints dx off
    exact ne (ax.trans xb)

omit h in
private theorem iterate_injective {α : Type} (f : α → α) (z : α)
    (inj : ∀ x y, f x = f y → x = y) (miss : ∀ x, f x ≠ z) :
    ∃ g : Nat → α, (∀ m n, g m = g n → m = n) ∧ g 0 = z ∧ ∀ n, g (n+1) = f (g n) := by
  let g : Nat → α := Nat.rec z (fun _ => f)
  refine ⟨g,?_,rfl,fun _ => rfl⟩
  intro m
  induction m with
  | zero =>
    rintro (_ | n) eq
    · rfl
    · exact (miss (g n) eq.symm).elim
  | succ m ih =>
    rintro (_ | n) eq
    · exact (miss (g m) eq).elim
    · exact congrArg Nat.succ (ih n (inj (g m) (g n) eq))

/-- Iterating from the omitted point gives distinct resources for
all natural numbers, each one the subject of a sourceIndividual edge. -/
theorem nat_injection :
    ∃ g : Nat → i.idom, (∀ m n, g m = g n → m = n) ∧
      ∀ n, ∃ a, i.iext (i.iIri owlSourceIndividual) (g n) a := by
  obtain ⟨f,z,a,b,diag,_,off,inj,miss⟩ := h.proper_injection
  obtain ⟨g,hg,start,step⟩ := iterate_injective f z inj miss
  refine ⟨g,hg,?_⟩
  rintro (_ | n)
  · rw [start]
    exact ⟨a,off.1⟩
  · rw [step]
    exact ⟨g n,(diag _).1⟩

omit h in
private theorem eventually_outside {α : Type} (g : Nat → α)
    (inj : ∀ m n, g m = g n → m = n) (xs : List α) :
    ∃ k, ∀ n, k ≤ n → g n ∉ xs := by
  induction xs with
  | nil => exact ⟨0,fun _ _ => List.not_mem_nil⟩
  | cons x xs ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases hit : ∃ n, g n = x
    · obtain ⟨m,rfl⟩ := hit
      refine ⟨max k (m+1),fun n hn mem => ?_⟩
      rcases List.mem_cons.mp mem with eq | tail
      · have := inj n m eq
        omega
      · exact hk n (by omega) tail
    · exact ⟨k,fun n hn mem =>
        (List.mem_cons.mp mem).elim (fun eq => hit ⟨n,eq⟩) (hk n hn)⟩

/-- Any finite list misses a resource, even allowing repetitions. -/
theorem outside (xs : List i.idom) : ∃ x, x ∉ xs := by
  obtain ⟨g,inj,_⟩ := h.nat_injection
  obtain ⟨k,hk⟩ := eventually_outside g inj xs
  exact ⟨g k,hk k (Nat.le_refl _)⟩

theorem not_surjective {n : Nat} (e : Fin n → i.idom) : ¬ ∀ x, ∃ k, e k = x := by
  obtain ⟨x,hx⟩ := h.outside (List.ofFn e)
  exact fun onto => hx (List.mem_ofFn.mpr (onto x))

end Pattern
end NegativeInfinity

namespace SemanticTables
variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
include h

theorem negative_pattern : NegativeInfinity.Pattern i :=
  NegativeInfinity.of_rows h.relations.sameAs h.relations.differentFrom
    h.vocabulary.properties.sameAs.1 h.vocabulary.properties.differentFrom.1
    h.properties.negativeIndividual h.properties.negativeIndividualWitness

/-- The infinite family lies in the extension of
owl:NegativePropertyAssertion by the domain in Table 5.3. -/
theorem negative_infinite :
    ∃ g : Nat → i.idom, (∀ m n, g m = g n → m = n) ∧
      ∀ n, icext i (g n) (i.iIri VocabularyTables.owlNegativePropertyAssertion) := by
  obtain ⟨g,inj,links⟩ := h.negative_pattern.nat_injection
  refine ⟨g,inj,fun n => ?_⟩
  obtain ⟨a,ha⟩ := links n
  exact (h.vocabulary.properties.sourceIndividual.2 _ a ha).1

theorem no_finite_enumeration (xs : List i.idom) : ¬ ∀ x, x ∈ xs := by
  obtain ⟨x,hx⟩ := h.negative_pattern.outside xs
  exact fun all => hx (all x)

end SemanticTables

#print axioms NegativeInfinity.of_rows
#print axioms NegativeInfinity.Pattern.proper_injection
#print axioms NegativeInfinity.Pattern.nat_injection
#print axioms NegativeInfinity.Pattern.not_surjective
#print axioms SemanticTables.negative_infinite
#print axioms SemanticTables.no_finite_enumeration

end L4Factoidal.OWL.RdfBased
