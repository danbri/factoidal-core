# OWL 2 RL/RDF rule consequence, 23 December 2026

## Which question does the checker answer?

[Conformance §2.2.1](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Entailment_Checker)
gives an RL checker the Full input language. Under RDF-Based Semantics
there are two questions.

* For a Boolean answer, does the premise entail the conclusion under
  RDF-Based Semantics? This is a **MUST** about the answer's polarity.
* Does the premise together with R entail the conclusion in first-order
  logic? If so the checker **SHOULD NOT** return Unknown.

A countermodel to R with the premise can permit Unknown. It does not
justify False without an RDF-Based countermodel. The theorem
`Context.boolean` in [RLCheckerTheory](../formal/lean4/L4Factoidal/OWL/RLCheckerTheory.lean)
uses Definition 4.5 with the selected datatype map and tuple option.
`Context.unknown_iff` and `Context.decides` use a different proposition
for the recommendation, including on Full inputs outside RL syntax.
The latter theorem assumes termination, sufficient resources and
compliance with the recommendation.

The two editions of Profiles have the same §4.3 rule text.
The contract distinguishes the [2009 edition](https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/)
before and after XSD 1.1 became a Recommendation and the 2012 edition.
First-edition RDF-Based truth and Direct truth are parameters here.
The context requires a valid RDF 2004 graph for each Full document.
It leaves construction of these graphs, import resolution and the
external datatype standards to the caller.

## The independent theory

[RLFirstOrder](../formal/lean4/L4Factoidal/OWL/RLFirstOrder.lean)
and [RLConsequence](../formal/lean4/L4Factoidal/OWL/RLConsequence.lean)
define `RL.FO` on graph sets, preserving the separate RDF 2004 plain
and typed literal forms. Each blank is existential within its graph.
[RLGraphTheory](../formal/lean4/L4Factoidal/OWL/RLGraphTheory.lean)
proves invariance under graph isomorphism and that a merge expresses
the conjunction of two graph sentences. One regression proves that
a union sharing a blank can be false when that conjunction is true.
The bare consequence relation also accepts raw graphs. Syntax validity
is a separate premise at the document boundary.

[Profiles §4.3](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules)
uses a ternary predicate T. Inferred facts may have a literal as subject
or a variable denoting any domain element in predicate position.
Table 3 is read as a nonempty sequence of cells ending in `rdf:nil`.
Fresh variables need not denote different resources. Repeated positions
and multiple readings of one head are allowed.

| Tables | Named rows | Lean predicates |
| --- | ---: | --- |
| 4 and 8 | 9 + 5 | [Equality and Datatypes](../formal/lean4/L4Factoidal/OWL/RLEqualityTheory.lean) |
| 5 and 9 | 20 + 20 | [Properties and Schema](../formal/lean4/L4Factoidal/OWL/RLPropertyTheory.lean) |
| 6 and 7 | 19 + 5 | [Classes and ClassAxioms](../formal/lean4/L4Factoidal/OWL/RLClassTheory.lean) |

All 78 rows constrain a common interpretation. The 32 RL datatypes
in §4.2.1 restrict the datatype column of Table 8. A literal has a
value when valid and interpreted by the supplied meanings, including
any further mappings. Extra mappings can affect the theory. Unmapped
or ill-typed literals acquire no data value by default. The equality
rules govern `owl:sameAs` as a predicate. No unique name assumption
or finite carrier is imposed.

[RLCanonicalModel](../formal/lean4/L4Factoidal/OWL/RLCanonicalModel.lean)
takes the RDF names and premise witness symbols as a carrier. A triple
holds there if it holds under every model of the rules with every
assignment satisfying the premise. The pullback proofs preserve each
table, including rules with false heads, for a nonempty family of models.
Consequently the canonical structure satisfies R exactly when the
premise is consistent. For inconsistent premises the total relation
still answers every positive graph question. A single substitution for
all conclusion blanks works uniformly whenever the consequence holds.
The intersection theorem also characterises individual triples by the
least relation on symbols in the consistent case.

[RLConsistency](../formal/lean4/L4Factoidal/OWL/RLConsistency.lean)
constructs a model of R for the empty graph for every supplied datatype
specification. This model refutes the triple
`rdf:type rdf:type rdf:Property`. The proof also constructs a model
including all the RDF 2004 §3.1 axioms, where the triple follows.
`EmptyModel.separates` proves it under RDF-Based Semantics even without
any additional premises. For this pair an Unknown answer meets the RL
rule recommendation and False violates the Boolean obligation.

[RLAxiomaticTriples](../formal/lean4/L4Factoidal/OWL/RLAxiomaticTriples.lean)
allows independent selection from the RDF and RDFS tables, including
individual instances of infinite families. Adding ground axioms to the
theory is equivalent to adding their graph to the premise for both
consistency and consequence. The explicit options so far cover those
two tables. Other additional facts and implications can be supplied as
parameters.

No algorithm for computing the canonical relation, proof of Theorem PR1 or equivalence
with the extended engine is claimed.

## Evidence from the RL-labelled file

The native engine uses extensions, including witness creation under
extra comprehension assumptions. Its 126 matches on 91 cases include
58 Approved RDF-Based consistency or negative answers without a required
model. One case in the file has no reasoning task. Four of the tasks
explicitly exclude RDF-Based Semantics.

The [evidence table](test-results/owl-rl-evidence.tsv) joins the
independent reviews by case IRI and task. It uses the graph projection
and external assumptions of the [RDF-Based review](20261222-owl-compatibility.md)
and separately records exact-document results. Neither a native pass
nor a failure to find a clash counts towards the independent total.

| Initial independent review | Applicable | Reader eligible | Matches | Disagreements | Unknown |
| --- | ---: | ---: | ---: | ---: | ---: |
| All | 122 | 115 | 100 | 5 | 17 |
| Approved | 98 | 93 | 83 | 5 | 10 |

The [integer range countermodel](20261223-owl-integer-range.md) adds
one Approved negative answer to those initial counts. The
[qualified maximum model](20261223-owl-qualified-and-existential-models.md)
adds an Approved consistency match and an Approved disagreement.
The [disjoint data property model](20261223-owl-disjoint-data.md)
adds one more of each. The totals are **103/122** and **86/98 Approved**,
with seven disagreements, 12 unknowns overall and five Approved unknowns.
The joint-map proofs supply models for 57 of the 58 Approved consistency
or negative answers. One of the initial 83 Approved matches required the
original plain literal forms. The [separate import comparison](20261223-owl-imports-and-complements.md)
supplies a model and a positive entailment under an explicit two-graph
premise. These two additional answers give **105/122** and **88/98
Approved** under that choice. This covers all 58 model obligations.
[Following supplied links](20261223-owl-import-chains.md) selects
that same premise for this example. The other three import examples
add no RL-labelled tasks.

[Mapping from Functional Syntax](20261223-owl-forward-data.md)
adds the three Approved contradictions whose only normative input is
Functional Syntax. They require a tolerant prefix policy. With selected
imports the total rises to **108/122** with seven disagreements and
seven unknowns. The Approved slice has **91/98** with seven disagreements
and no unknowns. Requiring strict prefix declarations leaves the
earlier counts unchanged. The three additional answers have proofs
both under RDF-Based Semantics and in the first-order RL/RDF rules.
Each answer counts once.

The seven disagreements are conditional countermodels
to expected positive entailments. Three require complement resources
(`DisjointClasses-001`, `-003` and `New-Feature-ObjectQCR-002`),
three require lists
(`New-Feature-DisjointObjectProperties-002`, `New-Feature-DisjointDataProperties-002`
and `WebOnt-I5.5-005`)
and one requires a restriction resource (`WebOnt-I5.26-010`).
[Section 8](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Comprehension_Conditions)
is informative. The existence of a suitable resource is a separate
obligation. Changing the test expectation or adding that assumption
silently would obscure the discrepancy.

## Reproduction

In `formal/lean4`, build `L4Factoidal.SemanticsImports`,
`L4Factoidal.OWL.RLFirstOrderTests` and `l4owl-probe` with Lake.
Run `.lake/build/bin/l4owl-probe --owl-version 2012 profile-RL.rdf`
and save the output. At the repository root run
`python3 -I tools/owl-rl-evidence-audit.py --probe-log PATH`.
The default keeps the single-document restriction. Use
`--import-mode selected` to follow the supplied links,
`--import-mode rootOnly` to take only the root documents or
`--import-mode withSupport` to include every supplied document.
Use `--forward` for the Functional Syntax comparison with strict headers.
Add `--prefix-mode tolerant` to admit coherent repetitions.
The audit checks the native diagnostics independently of its evidence
totals. Use `--tsv` for all rows and `--strict` to require a match for
every applicable task. Strict still fails. The W3C gate compares the
table and runs mutation controls as regression checks.
