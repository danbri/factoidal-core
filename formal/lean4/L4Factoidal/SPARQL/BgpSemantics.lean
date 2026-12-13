/-
SPARQL 1.1 Query Language, Recommendation 21 March 2013,
[§18.3.1](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql).
A basic graph pattern before blank-node rewriting. The graph argument
is the scoping graph of §18.3.2. A new instance mapping is quantified for
each BGP. No query parser, variable-name encoding or evaluator is imported.

The pattern positions use the 1.1 syntax. As elsewhere in the algebra,
the application to the Recommendation assumes RDF 1.1 data terms.
-/
import L4Factoidal.RDF.GraphDenotation
import L4Factoidal.SPARQL.BagSpec

namespace L4Factoidal.SPARQL.BgpSpec

open L4Factoidal.RDF
open BagSpec

/-- Subject and object positions of a triple pattern. The alphabet keeps
query variables and blank-node labels apart even for identical spellings. -/
inductive Slot where
  | var (v : String)
  | blank (b : BNodeId)
  | iri (i : WfIri)
  | literal (l : WfLiteral)

/-- §18.1.5. A predicate position can only be an IRI or variable. -/
structure Pattern where
  s : Slot
  p : WfIri ⊕ String
  o : Slot

/-- §18.1.6. A basic graph pattern is a set of triple patterns. A finite
query AST supplies an enumeration at the boundary with the evaluator. -/
structure PatternSet where
  holds : Pattern → Prop

namespace PatternSet

instance : Membership Pattern PatternSet := ⟨PatternSet.holds⟩
instance : EmptyCollection PatternSet := ⟨⟨fun _ => False⟩⟩

/-- Extensionality.
Says: identical membership gives the same BGP.
Does not say: renaming a blank-node label gives literal set equality. -/
@[ext] theorem ext {ps qs : PatternSet} (same : ∀ p, p ∈ ps ↔ p ∈ qs) : ps = qs := by
  cases ps
  cases qs
  exact congrArg PatternSet.mk (funext fun p => propext (same p))

/-- Empty set.
Says: the empty BGP contains no triple patterns.
Does not say: the empty BGP has no solutions. -/
@[simp] theorem notMem_empty (p : Pattern) : p ∉ (∅ : PatternSet) := id

def ofList (ps : List Pattern) : PatternSet := ⟨fun p => p ∈ ps⟩

/-- Correspondence.
Says: the set contains exactly the enumerated patterns.
Does not say: the enumeration is unique. -/
@[simp] theorem mem_ofList (p : Pattern) (ps : List Pattern) :
    p ∈ ofList ps ↔ p ∈ ps := Iff.rfl

/-- Idempotence.
Says: repeating a pattern leaves the set unchanged.
Does not say: two distinct patterns can always be merged. -/
@[simp] theorem ofList_duplicate (p : Pattern) (ps : List Pattern) :
    ofList (p :: p :: ps) = ofList (p :: ps) := by
  apply ext
  intro q
  simp

end PatternSet

def Pattern.usesVar (p : Pattern) (v : String) : Prop :=
  p.s = .var v ∨ p.p = .inr v ∨ p.o = .var v

def Pattern.usesBlank (p : Pattern) (b : BNodeId) : Prop :=
  p.s = .blank b ∨ p.o = .blank b

/-- RDF instance mappings are functions. Thus equality of witnesses is
pointwise, independent of any association-list order or shadowing. -/
abbrev Assignment := BNodeId → Option Term

namespace Semantics

def denote (μ : Mapping) (σ : Assignment) : Slot → Option Term
  | .var v => μ.value v
  | .blank b => σ b
  | .iri i => some (.iri i)
  | .literal l => some (.literal l)

/-- P = μ(σ) applied at each position. Requiring a concrete RDF triple
rules out substitutions producing a literal subject or non-IRI predicate. -/
def Instance (μ : Mapping) (σ : Assignment) (p : Pattern) (t : Triple) : Prop :=
  denote μ σ p.s = some t.s.toTerm ∧
  (match p.p with
    | .inl i => i = t.p
    | .inr v => μ.value v = some (.iri t.p)) ∧
  denote μ σ p.o = some t.o

/-- Both restrictions have exactly the domain of the names in the pattern.
No extension off that domain can inflate a witness count. All triples
must match under the same μ and σ. Data graph order and repetition are
irrelevant to membership. -/
def Witness (bgp : PatternSet) (g : GraphDen) (μ : Mapping) (σ : Assignment) : Prop :=
  (∀ v, (μ.value v).isSome = true ↔ ∃ p ∈ bgp, p.usesVar v) ∧
  (∀ b, (σ b).isSome = true ↔ ∃ p ∈ bgp, p.usesBlank b) ∧
  ∀ p ∈ bgp, ∃ t ∈ g, Instance μ σ p t

/-- §18.3.1. Each distinct RDF instance mapping contributes one to
the multiplicity. A bag has finite support and natural cardinalities, so
this relation need not have a solution on arbitrary infinite graphs. -/
def Answers (bgp : PatternSet) (g : GraphDen) (result : Bag) : Prop :=
  ∀ μ, SumOver (Witness bgp g μ) (fun _ => 1) (result.card μ)

/-- The set of assignments fixes the answer bag, including multiplicities. -/
theorem Answers.unique {ps : PatternSet} {g : GraphDen} {a b : Bag}
    (ha : Answers ps g a) (hb : Answers ps g b) : a = b :=
  Bag.ext fun μ => (ha μ).unique (hb μ)

/-- No variable or blank-node assignments are possible outside
the domain of the empty pattern. -/
theorem empty_witness (g : GraphDen) (μ : Mapping) (σ : Assignment) :
    Witness ∅ g μ σ ↔ (∀ v, μ.value v = none) ∧ σ = fun _ => none := by
  simp [Witness, funext_iff]

/-- A single solution of multiplicity one for the empty pattern. -/
theorem empty_answers (g : GraphDen) (a : Bag) :
    Answers ∅ g a ↔ ∀ μ, (∀ v, μ.value v = none) ∧ a.card μ = 1 ∨
      ¬ (∀ v, μ.value v = none) ∧ a.card μ = 0 := by
  constructor
  · intro h μ
    by_cases hm : ∀ v, μ.value v = none
    · exact .inl ⟨hm, (h μ).unique ⟨[fun _ => none], by simp,
        fun σ => by simp [empty_witness, hm], rfl⟩⟩
    · exact .inr ⟨hm, (h μ).unique ⟨[], .nil, fun σ => by simp [empty_witness, hm], rfl⟩⟩
  · intro h μ
    rcases h μ with ⟨hm, hc⟩ | ⟨hm, hc⟩
    · exact ⟨[fun _ => none], by simp, fun σ => by simp [empty_witness, hm], hc⟩
    · exact ⟨[], .nil, fun σ => by simp [empty_witness, hm], hc⟩

#print axioms Answers.unique
#print axioms empty_answers

end Semantics

#print axioms PatternSet.ext
#print axioms PatternSet.ofList_duplicate

end L4Factoidal.SPARQL.BgpSpec
