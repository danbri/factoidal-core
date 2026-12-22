# OWL 2 Direct Semantics and checked witnesses, 22 December 2026

## Specification

The reference is the [OWL 2 Direct Semantics, second edition](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/),
especially Tables 4–10 and §§2.3.7–2.5. All Lean names below are
relative to `L4Factoidal.OWL`.

* `DirectCountermodels` proves `DS.Interpretation.model_iff_cover`.
  For each assignment to anonymous individuals, a representative need
  only agree on the labels used by the conclusion. An interpretation
  fails to model that conclusion exactly when **every** representative
  fails some axiom. Which axiom fails may depend on the representative.
  The premise has its own choice of assignment.
* `DirectExistential` proves `DS.Interpretation.fresh_successor_iff`.
  An assertion that `a` has a `p` successor in `C` can be replaced by
  `p(a, _:x)` together with `C(_:x)` when the label is fresh for the
  rest of the ontology and for `C`. One assignment witnesses both
  assertions. The proof permits anonymous individuals inside `C`.
* `DirectSelf` proves that disjointness of a class with
  `ObjectHasSelf(p)` excludes a self edge at every instance of that
  class. Inverting the property preserves self edges.
* `DirectDifference` derives inequalities from functional or inverse
  functional properties and disjointness, without assuming distinct
  names denote distinct individuals.
* `DirectRange` proves domain and range equivalences with existential
  and universal restrictions. `DirectImplications` proves preservation
  of membership along selected class implications, including equality
  of structural identities, and consequences of cardinality bounds.

These statements use arbitrary interpretations and predicates on
axioms. No enumeration, search budget or test metadata enters them.
For instance, suppose a conclusion says that the same anonymous
individual belongs to A and to its complement. Each assertion alone can
hold in a two-object interpretation. No one assignment makes both true.
Using two different labels changes the answer. See `FiniteCheckTests`.

## Implementation

`FiniteInterpretation` proposes a nonempty object domain with a separate
data domain `Option V`. Values embed by `some`. The data domain can be
infinite. All objects are in NAMED for these candidates. Distinct names
can coincide. At each subject the proposed extension of a data property
is empty or universal. This supports data property assertions without
supporting arbitrary data restrictions.

`FiniteExpressions`, `FiniteRelations`, `FiniteClasses` and `FiniteWitness`
prove that accepted checks agree with the interpretation. Cardinality
counts distinct objects. Chains preserve order. Lists enumerate the
axiom sets and `Finite.Model.accepts_congr` proves that changing order or
repetitions without changing membership preserves acceptance.
`FiniteCountermodels` proves that its enumeration covers the assignments
of all occurrences in the conclusion. `FiniteWitnessSets` proves that
the assignment cover comprises every function extended by zero outside
that support. Both its membership and its budget test are invariant
under any enumeration of the same axiom set. The resulting theorem
`Finite.Model.counterexample_congr` applies to both inputs at once.
A rejected candidate gives no
answer. For a counterexample, the entire premise must hold and at
least one supported axiom must fail under each conclusion assignment.

`Finite.verify` checks a supplied candidate independently of
`Finite.search`. The latter tries one to four objects, with default
limits of 128 input axioms, six varying bits on a singleton and 256
conclusion assignments. An additional singleton proposal starts with
assertions and nonempty nominals, then propagates named class membership
through three rounds of inclusions and equivalences. Even if this misses
a longer chain, the verifier still checks every axiom.
The fixed limits include 64 levels of class syntax and 128 links per
property chain. On larger candidates the defaults allow six nested object quantifiers or
cardinalities and property chains of length 64. These limits apply to the producer.
There is no general finite model assumption or wall clock guarantee.

`Verification.solve` can also return proofs from `ImpliedClash`,
`DifferentCheck`, `RangeCheck`, `SelfClash` and `SuccessorCheck`.
For the last check a named subject and a property must supply one
successor that can serve for the entire conclusion. In particular,
two independent existential restrictions cannot justify a shared
target for two properties. Both new checks prove `check_congr` for
arbitrary enumerations of their input sets. The bounded producer can
still vary its proposals with the order and number of input occurrences.
The limits constrain the producer of finite candidates. They have no
effect on the logical inference rules.

The only inputs to `Verification.solve` are limits, premise
axioms and an optional conclusion. Absence asks about consistency.
An empty conclusion asks an entailment question with a true answer.
An unsupported input or exhausted search can leave either question open.

`Verification.consistency_sound` and `Verification.entailment_sound`
give an equivalence for every returned answer. The second theorem
requires the conclusion to be in scope. Applications to OWL questions
under §2.5 must use a common vocabulary and datatype map agreeing with
the standard, and establish scope for **both** inputs. In particular,
literal denotation cannot be inferred from successful XML parsing.

`MappingVerification` transports both equivalences to the axiom sets of
the actual resolved families via `Mapping.Resolve.Result.logical_eq`.
The `consistency_context` and `entailment_context` corollaries use
`DS.Context`, which carries map agreement. Each family needs evidence
of scope for all its logical axioms. DL and profile classification still
need the individual source documents.

`Mapping.Resolve.Verified.check` combines the preceding family checker
with this additional source of evidence. `Report.retains` proves that it
keeps every prior definite answer and its provenance. `consistency` and
`entailment` in the same namespace prove the response meets the OWL 2
[Conformance §2.2.1](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
obligations for a shared context and the recorded datatype assumptions.
The caller records any failure. A recorded failure takes precedence over
the result. In its absence a normal search can be inconclusive.

## Checks

The twelve witness and inference test modules below contain 279 executable assertions,
including budget exhaustion, inverse properties, keys, anonymous
individuals, duplicate axioms and negative controls. From `formal/lean4` run

```sh
lake build L4Factoidal.OWL.MappingVerification L4Factoidal.OWL.VerifiedDirectTests
lake build L4Factoidal.OWL.FiniteExpressionsTests L4Factoidal.OWL.FiniteRelationsTests \
  L4Factoidal.OWL.FiniteClassesTests L4Factoidal.OWL.FiniteCheckTests \
  L4Factoidal.OWL.FiniteVerificationTests L4Factoidal.OWL.ImpliedClashTests \
  L4Factoidal.OWL.RangeCheckTests L4Factoidal.OWL.DifferentCheckTests
lake build L4Factoidal.OWL.SelfClashTests L4Factoidal.OWL.SuccessorCheckTests \
  L4Factoidal.OWL.VerifiedNominalTests
```

These are development checks. The W3C case scores have separate denominators.
