/-
Finite presentations of the SPARQL 1.1 BGP semantics. This interface uses
association lists and sequences. See BgpSemantics for the independent
definition on partial functions and bags, and BagRefinement.answers_iff
for the proof that the two presentations agree.
-/
import L4Factoidal.SPARQL.BgpSemantics
import L4Factoidal.SPARQL.AlgebraSpec

namespace L4Factoidal.SPARQL.BgpSpec

open L4Factoidal.RDF
open AlgebraSpec

def denote (mu : SMap) (σ : Assignment) : Slot → Option Term
  | .var v => sval v mu
  | .blank b => σ b
  | .iri i => some (.iri i)
  | .literal l => some (.literal l)

/-- P = μ(σ) applied at each position. Requiring a concrete RDF triple
rules out substitutions producing a literal subject or non-IRI predicate. -/
def Instance (mu : SMap) (σ : Assignment) (p : Pattern) (t : Triple) : Prop :=
  denote mu σ p.s = some t.s.toTerm ∧
  (match p.p with
    | .inl i => i = t.p
    | .inr v => sval v mu = some (.iri t.p)) ∧
  denote mu σ p.o = some t.o

/-- Both restrictions have exactly the domain of the names in the pattern.
No extension off that domain can inflate a witness count. All triples
must match under the same μ and σ. Data graph order and repetition are
irrelevant to membership. -/
def Witness (bgp : PatternSet) (g : GraphDen) (mu : SMap) (σ : Assignment) : Prop :=
  (∀ v, (sval v mu).isSome = true ↔ ∃ p ∈ bgp, p.usesVar v) ∧
  (∀ b, (σ b).isSome = true ↔ ∃ p ∈ bgp, p.usesBlank b) ∧
  ∀ p ∈ bgp, ∃ t ∈ g, Instance mu σ p t

/-- The multiplicity of each mapping is the cardinality of its set of
distinct witnesses. A finite enumeration with no repetitions states
that cardinality without specifying a search procedure. -/
def Answers (bgp : PatternSet) (g : GraphDen) (rows : SMultiset) : Prop :=
  ∀ mu, ∃ ws : List Assignment, ws.Nodup ∧
    (∀ σ, σ ∈ ws ↔ Witness bgp g mu σ) ∧ mult mu rows = ws.length

theorem Answers.occurs {bgp : PatternSet} {g : GraphDen} {rows : SMultiset}
    (h : Answers bgp g rows) (mu : SMap) :
    Occurs mu rows ↔ ∃ σ, Witness bgp g mu σ := by
  obtain ⟨ws, _, hall, hcount⟩ := h mu
  rw [← mult_pos_iff_occurs, hcount]
  simp only [← hall]
  cases ws <;> simp

/-- Uniqueness.
Says: the witness relation fixes the multiplicity of every solution mapping.
Does not say: there is a distinguished sequence order. -/
theorem Answers.mult_eq {ps : PatternSet} {g : GraphDen} {rows rows' : SMultiset}
    (h : Answers ps g rows) (h' : Answers ps g rows') (mu : SMap) :
    mult mu rows = mult mu rows' := by
  obtain ⟨ws, nd, mem, count⟩ := h mu
  obtain ⟨ws', nd', mem', count'⟩ := h' mu
  rw [count, count']
  exact Nat.le_antisymm
    (nd.length_le_of_subset (fun {σ} hs => (mem' σ).mpr ((mem σ).mp hs)))
    (nd'.length_le_of_subset (fun {σ} hs => (mem σ).mpr ((mem' σ).mp hs)))

/-- Equal graph membership suffices for the full answer relation,
including multiplicities. -/
theorem same_graph {g g' : GraphDen} (same : ∀ t, t ∈ g ↔ t ∈ g')
    (bgp : PatternSet) (rows : SMultiset) :
    Answers bgp g rows ↔ Answers bgp g' rows := by
  rw [GraphDen.ext same]

/-- Invariance under equal sets of triple patterns.
Says: pattern order and repetition preserve every solution multiplicity.
Does not say: changing the set of patterns preserves answers. -/
theorem same_patterns {ps qs : PatternSet} (same : ∀ p, p ∈ ps ↔ p ∈ qs)
    (g : GraphDen) (rows : SMultiset) : Answers ps g rows ↔ Answers qs g rows := by
  rw [PatternSet.ext same]

/-- The empty BGP has a single witness, the empty assignment. -/
theorem empty_answers (g : GraphDen) : Answers ∅ g [[]] := by
  intro mu
  have empty : ∀ σ, Witness ∅ g mu σ ↔ SMapEq mu [] ∧ σ = fun _ => none := by
    intro σ
    simp [Witness, SMapEq, funext_iff, show ∀ v, sval v [] = none from fun _ => rfl]
  by_cases hm : SMapEq mu []
  · refine ⟨[fun _ => none], by simp, ?_, ?_⟩
    · simp [empty, hm]
    · simp [mult, smapEqb_complete hm]
  · refine ⟨[], by simp, ?_, ?_⟩
    · simp [empty, hm]
    · have he : smapEqb mu [] = false := by
        cases h : smapEqb mu []
        · rfl
        · exact absurd (smapEqb_sound h) hm
      simp [mult, he]

#print axioms Answers.occurs
#print axioms Answers.mult_eq
#print axioms same_graph
#print axioms same_patterns
#print axioms empty_answers

end L4Factoidal.SPARQL.BgpSpec
