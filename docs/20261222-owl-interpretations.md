# OWL 2 Direct DL interpretation checks, 22 December 2026

The [previous review](20261222-owl-successors-and-queries.md) had 257
matches. The [new table](test-results/owl-direct-witness-baseline.tsv)
preserves them and adds 47, including 43 Approved. The 411 tasks come
from the [unchanged catalogue](../third_party/testing/owl/all.rdf) of
711 tasks. The strict checks still fail.

| Direct DL review | Match | Unknown | Disagree | Approved matches |
|---|---:|---:|---:|---:|
| Family checks on RDF/XML | 185/411 | 226 | 0 | 159/350 |
| With additional verified evidence | 304/411 | 106 | 1 | 271/350 |
| Same, where RDF/XML is normative | 304/385 | 80 | 1 | 271/329 |
| Functional-Style Syntax where normative | 103/103 | 0 | 0 | 78/78 |
| At least one normative syntax | 338/411 | 72 | 1 | 295/350 |
| Every normative syntax | 330/411 | 80 | 1 | 292/350 |

Of the 106 unknowns, 26 lack a normative RDF/XML document, 20 are
outside the current mapping and 60 remain open after mapping. Those
60 comprise 10 consistency, 36 inconsistency, 13 positive entailment
and one negative entailment task. The [disagreement on 909](20261214-owl-direct-909.md)
remains. No disputed label is treated as a match. Across the overlapping
EL, QL and RL labels the RDF/XML results are 103/114, 76/81 and 106/120.
These are Direct DL checks on labelled inputs. They do not measure
profile recognition, RDF-Based reasoning or a public API.

## Model theory

The independent [specification](../formal/lean4/L4Factoidal/OWL/Spec.lean)
uses [OWL 2 Direct Semantics](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/),
Tables 4–6 and 10. Six additions concern arbitrary interpretations.

* Data bounds of zero and one reduce to existence conditions, even
  over an infinite data domain.
* Lower bounds add when the sets of qualifying successors are disjoint.
* A functional superproperty or a local upper bound of one can force
  two existential restrictions to share a witness.
* A functional property with a required fixed value at every member of
  its domain is a constant function on that class.
* A two-name enumeration covering two distinct objects forces an
  inequality. Different names alone imply no such inequality.
* Small enumerated ranges and self-loops imply property characteristics
  under the stated hypotheses on symmetry or inverse functionality.

## Evidence and limits

The [evidence dispatcher](../formal/lean4/L4Factoidal/OWL/FiniteVerification.lean)
has soundness theorems for both kinds of question. The obligations on
scope, import resolution and datatype maps in the [proof guide](20261222-owl-direct-witnesses.md)
still apply. Of 304 matches, 284 are independent of the datatype map.
The remainder use the specific laws in the table. The XML parser and
its correspondence to the intended graph remain trusted inputs.

| New evidence | Count | Examples |
|---|---:|---|
| Verified finite object models | 27 | 501, 503 and 605 |
| Verified finite countermodel | 1 | ObjectPropertyChain-BJP-004 |
| Forced common successors | 10 | 040, 107 and 108 |
| Incompatible enumeration and union clauses | 2 | 502 and 504 |
| Adding disjoint lower bounds | 2 | 901 and 903 |
| Countermodels with disjoint ranges | 2 | 902 and 904 |
| Enumerated property ranges | 2 | SymmetricProperty-002 and TransitiveProperty-002 |
| Functional properties with a fixed value | 1 | equivalentProperty-004 |

The Boolean [proposal procedure](../formal/lean4/L4Factoidal/OWL/FiniteProposal.lean)
tries up to four objects. It can assign different names to the same
object. At a given object a data property is empty or relates it to
the whole data domain. The propositional encoding is an untrusted
heuristic. Only a successful independent verification of every premise
and, for a countermodel, exclusion of every anonymous assignment to the
conclusion supplies evidence. Search failure always leaves the result
open. No finite model property is assumed.

The review allows 512 written axioms, 16,384 units of encoding work
and 128 propagation passes or splits per domain. The library defaults
are 128 axioms and 4,096 units. Exhaustive bit enumeration and the
bound of 256 conclusion assignments are independent. The separate
proof search for incompatible clauses branches on up to 12 distinct
pairs. Its soundness proof quantifies over arbitrary domains. The
large disjoint countermodels use two intervals of natural numbers.
No enumeration of all possible interpretations is involved.

## Replay

Use the build and readers in the [previous review](20261222-owl-successors-and-queries.md)
with the additional test targets in [the regression script](../tools/check-w3c-semantics.sh).
Run its witness check from the repository root on the resulting log.

```sh
python3 tools/owl-witness-audit.py --log /tmp/owl-mapping.log \
  --min-correct 304 --min-approved 271 \
  --preserve docs/test-results/owl-direct-witness-baseline.tsv
```

The focused 397-job Lean build passed. The 16 witness audit tests, 17
foundation tests and Lean hygiene audit passed. The syntax comparison
was unchanged. The module reachability check still reports the same
30 unrelated modules. The full repository build was not run.
