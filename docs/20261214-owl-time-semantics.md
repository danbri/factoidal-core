# OWL 2 time instants, 14 December 2026

The [structural results](20261214-owl-structural-results.md) cover the
two remaining tasks and their limits.

At commit `57a586c3` the structural client matched all 78 approved
Direct DL tasks with normative Functional-Style Syntax. Over all
statuses it matched 101 of 103. Two tasks remained unknown and no
definite answer was wrong. The checked RDF/XML API resolved 45 of
411, including 36 of 350 approved. These are separate measurements.

## Specification

The reference texts are [OWL 2 Structural Specification §4.7](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants),
[Direct Semantics §§2.1–2.5](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
and [XSD 1.1 Part 2 §§3.3.7, 3.4.28, 5.4, D.2 and E.3](https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime).
Save the following in a Lean file and run `lake env lean` on it
from `formal/lean4`. The modules are in [OWL](../formal/lean4/L4Factoidal/OWL/).

```lean
import L4Factoidal.OWL.Spec
open L4Factoidal.OWL.DS.Time

#check midnight_valid
#check dayNumber_midnight
#check timeline_decimal
#check identity_iff
#check less_before_unzoned
#check less_after_unzoned
#check incomparable_iff
#check stamps_comparable
#check Form.functional
#check lexical_image
#check stamp_iff
#check Support.Full.minimum
#check Support.Minimum.padded
#check Support.MinimumFor.representative
#check Support.Disclosures
#check Agrees.image
#check Agrees.identity
#check Agrees.same_bound
#check Agrees.offsets_functional
#check agrees
#check standard
```

* `TimeCalendar` gives the seven properties. It uses the proleptic
  Gregorian calendar including year zero, exact finite decimal seconds
  and an optional offset in minutes. Midnight written as `24:00:00`
  advances the local date. The offset is preserved.
* `TimeSpelling` and `TimeLexical` define raw lexical forms by a
  rendering relation. Spelling uniqueness gives a partial function.
  `TimeSeconds` and `TimeImage` prove every valid value has a spelling,
  for unbounded years and fractional precision. A `dateTimeStamp`
  requires an explicit offset and shares its value with `dateTime`.
* `TimeOrder` and `TimeIdentity` distinguish comparisons from identity.
  With just one offset missing, strict order must hold when both extreme
  offsets are tried. At exactly fourteen hours the comparison is still
  indeterminate. Among timestamps every pair is comparable.
* `TimeSemantics` and `TimeLaws` give the four facets and prove the
  consequences in arbitrary agreeing Direct interpretations. In OWL's
  example, `1956-06-25T04:00:00-05:00` and `1956-06-25T10:00:00+01:00`
  are interchangeable bounds. Both denote 09:00 UTC. Their different
  offsets make them distinct fillers of a functional property, yielding
  a contradiction.
* `TimeMap` extends the [joint datatype map](20261214-owl-floating-semantics.md)
  to 23 of the 33 names. `standard` proves every included name is
  standard. The tag grammar and alternative rounding rules remain
  explicit parameters. The shared witness uses the reference rounding
  rule. Text facets and the other ten names remain incomplete here.

### Processor options

OWL §4.7 refers to lexical forms in XSD §5.4, which gives bounds on
values. `TimeSupport` interprets the minimum as every spelling of a
qualifying normalised local value. The year is in 0 through 9999 and
seconds are expressible to milliseconds. Thus `.999000` qualifies and
`.9991` falls outside the floor. The spelling `9999-12-31T24:00:00Z`
crosses into year 10000. `MinimumFor` exposes the choice of required
representatives. `Full` covers every lexical form. The separate
capacity and disclosure predicates record implementation obligations.
No processor limit changes the date or time denoted by a spelling.

## Implementation and evidence

`TimeReader` and `TimeCode` implement conversion and prove agreement
with the specification on every input, including rejection.
`TimeCheck.test_iff` proves both outcomes of a definite membership
answer. `RangeWitness` constructs a single interpretation for the entire
axiom set. The clash check uses required fillers and universal ranges.
Both checks can return inconclusive results.

`TimeScopeTests` gives a scope proof for each of the six axioms in each
approved premise, using the original IRIs. It proves satisfiability for
`Consistent-dateTime` by taking the same inclusive endpoint for both
bounds. In `Contradicting-dateTime-restrictions`, the required October
2007 value fails a July 2008 lower bound. These proofs start at the
structural axioms. Parsing and complete DL eligibility remain separate.

The [reproduction commands](20261214-owl-floating-semantics.md#reproduction)
apply here too. At this checkpoint 72 answers held for arbitrary maps
and 29 required specific datatype laws, including two labelled
`time-instants`. The two unknowns were `FS2RDF-literals-ar` and
`Inconsistent String Pattern with Disjoint Dataproperties`. The 1,238-job
build passed all 996 pinned regression checks, counting the two runs of
353 queries once. A separate build passed 443 jobs. Ten catalogue
controls passed and the import guard rejected 48 deliberate violations.
Hygiene was clean. The standalone reachability audit still identified
30 previously unbuilt modules. Strict OWL compatibility remains open.
