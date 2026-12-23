# Global restrictions in the two OWL 2 editions, 23 December 2026

[Compatibility](20261222-owl-compatibility.md) ·
[Document results](test-results/owl-direct-structure.tsv) ·
[Family checks](20261223-owl-family-syntax.md) ·
[Specification imports](20261222-specification-imports.md)

**470 of 488 required Direct DL input readings meet the modelled 2012
global restrictions.** The other 18 have no available RDF/XML reading.
All eleven structural checks hold on 464 inputs. The six further
failures are four Functional Syntax typing failures and two RDF/XML
arity failures. None of the logical answers changed.

| Direct DL requirement in every normative form | All tasks | Approved |
| --- | ---: | ---: |
| §11.2 | 391/411 | 338/350 |
| Axiom closure conditions | 390/411 | 337/350 |
| Eleven structural checks | 387/411 | 336/350 |
| Eleven checks and a supported answer with logical scope under the XML and XSD laws | 386/411 | 336/350 |

The [document table](test-results/owl-direct-structure.tsv) has one
row per case, syntax and required input role. One premise can be used
in several tasks. The [alternative Table 5 derivation](20261223-owl-table5-comparison.md)
is reported separately. No profile label is used as evidence of membership.

The two published versions of §11.2 give different answers on some
of the same structural inputs. The
[2009 Recommendation](https://www.w3.org/TR/2009/REC-owl2-syntax-20091027/#The_Restrictions_on_the_Axiom_Closure)
asks whether a suitable rooted forest exists. The
[2012 Recommendation](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure)
uses the graph induced by the assertions. It also adds two forbidden
class-expression positions.

[GlobalEditions](../formal/lean4/L4Factoidal/OWL/GlobalEditions.lean)
proves that **on a fixed, standardised-apart axiom closure with the same
datatype names, satisfying the 2012 global restrictions suffices for
2009**. The converse fails. Given the first-edition conditions, the
theorem `global_upgrade` identifies exactly the two remaining tests.
This result has no implication for parsing, datatype interpretations,
key semantics, or answers to reasoning tasks across editions.

## Scope of the decisions

The [specification](../formal/lean4/L4Factoidal/OWL/Spec.lean)
contains the relations and their consequences for arbitrary sets.
[GlobalCheck](../formal/lean4/L4Factoidal/OWL/GlobalCheck.lean) is
a client. Its `check_iff` proves both directions for a finite presentation
of a written closure. Its `family_iff` covers every imported source.
It takes an explicit `OWL2Reference` from
[ToolConformance](../formal/lean4/L4Factoidal/OWL/ToolConformance.lean).
The first edition before and after XSD 1.1 became a Recommendation
has the same §11.2 structural test. The normative status of the
referenced XSD features remains a separate question.

| 2012 document column | What a true value establishes |
| --- | --- |
| `basic` | The [original eight checks](20261223-owl-family-syntax.md), retained for comparison |
| `global` | All five §11.2 groups on every source's axiom closure |
| `closures` | `global` plus permitted entity vocabulary and §5.8.1 typing |
| `mandatory` | `closures` plus headers, ontology annotation names and structural arities |
| `uniqueNames`, `compatibleVersions` | Two independent recommendations restricted to the resolved sources |

There are eleven individual mandatory fields. The datatype restriction
has two decisions, for classification and order. A missing reading is
`unavailable` in each summary column. Its individual decisions are
blank. An axiom closure can meet §11.2 and fail a source multiplicity,
as in [the repeated-operand examples](20261223-owl-family-syntax.md#when-two-occurrences-give-one-operand).

[FamilyGlobal](../formal/lean4/L4Factoidal/OWL/FamilyGlobal.lean) and
[FamilySyntaxCheck](../formal/lean4/L4Factoidal/OWL/FamilySyntaxCheck.lean)
prove that on a successfully resolved family, the modelled DL conditions
are equivalent to `mandatory` together with the remaining map conditions.
These require the reference names, scope of logical literals and facets,
ontology annotation values and axiom annotations. Establishing the actual
§4 meanings of the lexical spaces, facets and values needs separate
evidence. A document claim also needs the grammar and conversion steps.

[MappingCheckedProfiles](../formal/lean4/L4Factoidal/OWL/MappingCheckedProfiles.lean)
proves the corresponding result for EL, QL and RL. The same reading
must also meet the profile's grammar, annotation and additional global
conditions. Failure eliminates that witness. Another mapping of the
document might succeed. An RL checker using Direct Semantics may receive
any DL document, even one outside the RL language.

## How property chains affect a closure

Consider the chain `p q` with target `r`. The chain makes `r` and its
inverse composite. Using `r` in a functional property axiom then
violates the requirement on simple roles. The chain alone creates no
subproperty link from `p` to `r`. It does require a strict comparison
from `p` to `r` when no exemption applies. A subproperty link back from
`r` to `p` makes such an order impossible.

* [RoleEdges](../formal/lean4/L4Factoidal/OWL/RoleEdges.lean) enumerates
  exactly the arrows and composite generators of the modelled §11.1
  relation. [RolePositions](../formal/lean4/L4Factoidal/OWL/RolePositions.lean)
  and [RoleSimplicity](../formal/lean4/L4Factoidal/OWL/RoleSimplicity.lean)
  cover nested class expressions as well as axiom positions. In a
  cardinality or self restriction the simple property requirement
  applies to its own property. Nested expressions are checked in turn.
  Reflexivity
  is restricted to occurring expressions. We retain the
  [earlier reading](20261214-owl-dl-conditions.md) of the named top
  and bottom properties. For an n-ary equivalent-property axiom we
  apply the printed binary arrow rule to every distinct pair, following
  §9.2.2. This extension of the binary wording is explicit.
* [RoleComparisons](../formal/lean4/L4Factoidal/OWL/RoleComparisons.lean)
  preserves ordered positions and the exceptions for top, transitivity
  and recursion at an endpoint. A chain `r q r` below `r` still requires
  `r < r` after removing either end. It fails even though the interior
  contains no `r`.
* [GlobalOrderPaths](../formal/lean4/L4Factoidal/OWL/GlobalOrderPaths.lean)
  proves a path characterisation of every comparison forced by §11.2.
  A path can use ordinary comparisons throughout. Alternatively it can
  change left orientations along a prefix ending at a named property,
  then follow ordinary comparisons. This follows the use of OP for
  both named operands in the order's first condition. Allowing every
  orientation change at an inverse destination would add comparisons.
  [RoleHierarchy](../formal/lean4/L4Factoidal/OWL/RoleHierarchy.lean)
  proves that testing for a return path for each forced comparison
  decides existence of the required order.

The finite traversal in [MappingReach](../formal/lean4/L4Factoidal/OWL/MappingReach.lean)
is shared by document retrieval, datatype dependencies, property
hierarchies and anonymous individuals. Given all edges, the starting
point and all targets cover every reachable vertex. The proof supplies
a sufficient bound. The code distinguishes positive paths from the
empty walk, which matters for cycles and self-loops.

## Anonymous individuals and imported sources

Both readings compare whole assertions by structural identity. A
repeated copy of an assertion counts once. Changing its annotations,
direction or property can produce a second assertion even if the
undirected adjacency is unchanged. An isolated vertex also counts.

| Condition | 2009 | 2012 |
| --- | --- | --- |
| Anonymous occurrence in same, different or negative assertions | Forbidden | Forbidden |
| Anonymous class operand in `ObjectOneOf` or `ObjectHasValue` | No additional ban here | Forbidden |
| Edges between anonymous individuals | Every assertion requires a parent-child link in a witness forest | The assertions determine the undirected graph |
| At most one assertion between adjacent anonymous individuals | Required | Required |
| At most one attachment to a named individual | At every root of the witness forest | At some vertex in each asserted component |

We read the bare `a` in the 2009 root clause as a named individual.
[Anonymous2009](../formal/lean4/L4Factoidal/OWL/Anonymous2009.lean)
requires a finite path to each vertex from a parentless root and at
most one parent per vertex. We allow additional witness links because
the text requires assertions to induce links in the forest and says
nothing about the converse. Links never add assertions to the ontology.
[RootedExtension](../formal/lean4/L4Factoidal/OWL/RootedExtension.lean)
proves that any nonempty asserted forest can be joined and rooted at
any one of its existing vertices. The proof uses classical choice and
does not assume finitely many vertices. A fresh invented vertex is
ineligible.

Consequently, in the 2009 reading one eligible vertex anywhere in a
nonempty forest suffices. [AnonymousEditions](../formal/lean4/L4Factoidal/OWL/AnonymousEditions.lean)
proves the equivalence, including the empty case. The two finite
clients are [Anonymous2009Check](../formal/lean4/L4Factoidal/OWL/Anonymous2009Check.lean)
and [AnonymousCheck](../formal/lean4/L4Factoidal/OWL/AnonymousCheck.lean).

For a concrete difference, let the child assert both `p(x,a)` and
`p(a,x)` with anonymous `x` and named `a`. Its importer asserts
`p(y,a)` with a different anonymous `y`. The child alone has no
eligible vertex. In the union, the 2009 witness can make `y` the parent
of `x`. In the 2012 asserted graph they are separate isolated vertices
and the component of `x` fails.
[GlobalCheckTests](../formal/lean4/L4Factoidal/OWL/GlobalCheckTests.lean)
proves all three statements on a family satisfying standardisation
apart. Both editions require checking the imported ontology.

[FamilyAnonymous](../formal/lean4/L4Factoidal/OWL/FamilyAnonymous.lean)
proves why the 2012 condition can be checked once at the root of a
properly scoped family. No assertion in a different ontology can
extend a component containing a child's anonymous label. An arbitrary
subset of axioms has no such guarantee. Declaration coverage and
datatype definitions still need their own checks at every source.

The [Francis example](20261214-owl-dl-conditions.md) remains a discrepancy.
The only anonymous vertex has four attachments. We follow the printed
restriction in each edition and keep the example as a regression test.

## Reproduction

The [regression script](../tools/check-w3c-semantics.sh) includes the
proofs, examples, replays and table comparisons. Given the combined
output of `Harness/OwlDirectExamples.lean` and `Harness/OwlMappingReview.lean`
in `direct.log`, run these checks from the repository root.

```sh
python3 -I tools/owl-scope-audit.py --log direct.log --structural-tsv |
  diff -u docs/test-results/owl-direct-structure.tsv -
python3 -I tools/owl-scope-audit.py --log direct.log --strict-global \
  --strict-closures --strict-structure
```

The diff was empty. The strict command returned 1. All three checks
require a reading for every input. Both Direct replays reproduced the
previous answers, and the separate header replay reproduced the input
diagnoses. The RDF-Based audit used the existing evidence tables.
The selected Lean build completed 1,077 jobs. The 167 foundation and
OWL audit tests passed. The foundation inventory has 341 independent
modules and the same 59 registered import exceptions as before.
