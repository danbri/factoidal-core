# Single-triple OWL 2 mapping after expression assignment

22 December 2026

[OWL 2 Mapping to RDF Graphs §3.2.5](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
requires a run of Tables 16 and 17 followed by a Table 18 run on the
residual graph. A list cell can be needed by another production. It
can even support an ordinary property assertion when the predicate
has a suitable assignment. Deleting list edges to speed up matching
would change the input.

[MappingBinaryRun](../formal/lean4/L4Factoidal/OWL/MappingBinaryRun.lean)
is a client of that specification. It tries to verify all single-triple
productions together after expression assignment. It checks the following
conditions.

1. Deduplicate the current enumeration. Partition it using the existing
   Table 18 predicate test and both object and data property assignments.
   The concatenation represents the same set of triples.
2. Check annotation priority on that set. Each ordinary triple must admit
   a Table 16 binary production. Leave possible compound main triples and
   reification frames to the general reader.
3. For each ordinary triple, prove that the rule can consume it now and
   that the rest of the enumeration represents exactly the set difference.
   A suffix retains the absence of higher-priority annotated matches.
4. Prove exhaustion of Tables 16 and 17 on the remainder. Check a complete
   Table 18 derivation. Any unconsumed list cell prevents success.

`Match.batch` returns the same proof-bearing `Extraction` type as
`Match.extract`. If a premise fails, `Match.extractAll` retries the
general reader on the complete original input. Both routes must witness
`Axioms.Run` and `Axioms.LegacyRun`. No uniqueness claim about alternative
legal parses is needed. `Checked.read_congr` and `Checked.readGraph_sound`
continue to apply to the resulting reader.

## Timing experiment

I measured the two Lean readers in the interpreter on the same normative
premise texts from the pinned OWL 2 `all.rdf` catalogue. The timer starts
with the extracted RDF/XML text in memory. It includes parsing, the older
reader, the diagnostic reader, canonicalisation, preparation, expression
matching and axiom extraction. The last two timing columns isolate the
extraction step. The machine was running a cold build at the same time.
These single-run observations indicate where the work went. They do not
establish a portable speed ratio.

| WebOnt description logic case | Ordinary axioms on both paths | Before | After | Extraction before | Extraction after |
| --- | ---: | ---: | ---: | ---: | ---: |
| 650 | 21 | 4.333 s | 2.287 s | 1.413 s | 0.119 s |
| 662 | 214 | 496.596 s | 40.966 s | 458.203 s | 3.622 s |

For case 662 the parser enumerated 592 triples. Canonicalisation left
541 distinct triples and preparation left 540. After expression matching,
294 remained, with 80 for Table 18. Both measurements checked complete
consumption. The comparison of counts is a regression check. The proofs
connect the returned axioms to the graph.

Run these checks from `formal/lean4`.

```sh
lake build L4Factoidal.OWL.MappingBinaryRunTests L4Factoidal.OWL.MappingCheckedTests \
  L4Factoidal.OWL.MappingResolveTests
```

The fourteen new controls exercise repeated and permuted triples,
ordinary and legacy productions in one graph, leftover list cells,
reserved predicates used as properties, annotation frames and property
chains. See [the Direct Semantics review](20261222-owl-direct-witnesses.md)
for the separate reasoning checks.
