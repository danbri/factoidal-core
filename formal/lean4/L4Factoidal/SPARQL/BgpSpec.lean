/-
SPARQL 1.1 Query Language, Recommendation 21 March 2013,
[§18.3.1](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql).
A basic graph pattern before blank-node rewriting. The graph argument
is the scoping graph of §18.3.2. A new instance mapping is quantified for
each BGP. No query parser, variable-name encoding or evaluator is imported.

The pattern positions use the 1.1 syntax. As elsewhere in the algebra,
the application to the Recommendation assumes RDF 1.1 data terms.
-/
import L4Factoidal.SPARQL.AlgebraSpec

namespace L4Factoidal.SPARQL.BgpSpec

open L4Factoidal.RDF
open AlgebraSpec

/-- Subject and object positions of a triple pattern. The alphabet keeps
query variables and blank-node labels apart even for identical spellings. -/
inductive Slot where
  | var (v : VarName)
  | blank (b : BNodeId)
  | iri (i : WfIri)
  | literal (l : WfLiteral)

/-- §18.1.5. A predicate position can only be an IRI or variable. -/
structure Pattern where
  s : Slot
  p : WfIri ⊕ VarName
  o : Slot

def Pattern.usesVar (p : Pattern) (v : VarName) : Prop :=
  p.s = .var v ∨ p.p = .inr v ∨ p.o = .var v

def Pattern.usesBlank (p : Pattern) (b : BNodeId) : Prop :=
  p.s = .blank b ∨ p.o = .blank b

/-- RDF instance mappings are functions. Thus equality of witnesses is
pointwise, independent of any association-list order or shadowing. -/
abbrev Assignment := BNodeId → Option Term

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
def Witness (bgp : List Pattern) (g : List Triple) (mu : SMap) (σ : Assignment) : Prop :=
  (∀ v, (sval v mu).isSome = true ↔ ∃ p ∈ bgp, p.usesVar v) ∧
  (∀ b, (σ b).isSome = true ↔ ∃ p ∈ bgp, p.usesBlank b) ∧
  ∀ p ∈ bgp, ∃ t ∈ g, Instance mu σ p t

/-- The multiplicity of each mapping is the cardinality of its set of
distinct witnesses. A finite enumeration with no repetitions states
that cardinality without specifying a search procedure. -/
def Answers (bgp : List Pattern) (g : List Triple) (rows : SMultiset) : Prop :=
  ∀ mu, ∃ ws : List Assignment, ws.Nodup ∧
    (∀ σ, σ ∈ ws ↔ Witness bgp g mu σ) ∧ mult mu rows = ws.length

theorem Answers.occurs {bgp : List Pattern} {g : List Triple} {rows : SMultiset}
    (h : Answers bgp g rows) (mu : SMap) :
    Occurs mu rows ↔ ∃ σ, Witness bgp g mu σ := by
  obtain ⟨ws, _, hall, hcount⟩ := h mu
  rw [← mult_pos_iff_occurs, hcount]
  simp only [← hall]
  cases ws <;> simp

/-- The answer relation reads the scoping graph as a set, even though
the carrier is a list. Reordering or repeating triples cannot add any σ. -/
theorem same_graph {g g' : List Triple} (same : ∀ t, t ∈ g ↔ t ∈ g')
    (bgp : List Pattern) (rows : SMultiset) :
    Answers bgp g rows ↔ Answers bgp g' rows := by
  simp only [Answers, Witness, same]

/-- The empty BGP has a single witness, the empty assignment. -/
theorem empty_answers (g : List Triple) : Answers [] g [[]] := by
  intro mu
  have empty : ∀ σ, Witness [] g mu σ ↔ SMapEq mu [] ∧ σ = fun _ => none := by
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
#print axioms same_graph
#print axioms empty_answers

end L4Factoidal.SPARQL.BgpSpec
