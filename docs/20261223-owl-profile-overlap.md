# OWL 2 DL ontologies can belong to any combination of profiles

23 December 2026

[OWL 2 Profiles §1](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Introduction)
says that no profile is a subset of another. Lean proves a stronger
result for the second edition. For every subset of EL, QL and RL,
there is a DL family with precisely those memberships. **The same
Direct interpretation is a model of all eight families.**

## Eight witnesses

Declare one object property `p` with IRI `urn:example:p`. Use the
following additional axioms, choosing one row. Each column names a
specific axiom written in Functional Syntax below the table.

| Symmetry | Chain | Reflexivity | Profiles |
| --- | --- | --- | --- |
| — | — | — | EL, QL, RL |
| Yes | — | — | QL, RL |
| — | Yes | — | EL, RL |
| — | — | Yes | EL, QL |
| Yes | Yes | — | RL |
| Yes | — | Yes | QL |
| — | Yes | Yes | EL |
| Yes | Yes | Yes | None |

```text
SymmetricObjectProperty(<urn:example:p>)
SubObjectPropertyOf(ObjectPropertyChain(<urn:example:p> <urn:example:p>) <urn:example:p>)
ReflexiveObjectProperty(<urn:example:p>)
```

Symmetry is excluded by EL, the chain by QL and reflexivity by RL.
Each axiom is permitted by the other two. The property chain says
that following `p` twice implies a `p` edge. Its two positions are
ordered and both count. The surrounding axiom collection is a set.

## What Lean proves

* [ProfileOverlap](../formal/lean4/L4Factoidal/OWL/ProfileOverlap.lean)
  calculates the exact profile conditions for **any** resolved family
  with this closure and no ontology annotations. The extra EL range
  requirement holds because there are no range axioms. The rule
  retains RL's separate restriction on the name of the property.
* [DirectUniversalProperty](../formal/lean4/L4Factoidal/OWL/DirectUniversalProperty.lean)
  makes `p` relate every ordered pair in an interpretation. This
  satisfies the three axioms simultaneously. Other interpretations
  can distinguish these theories.
* [ProfileWitness](../formal/lean4/L4Factoidal/OWL/ProfileWitness.lean)
  supplies the DL validity proof. The repeated property in
  `p ∘ p ⊑ p` meets the special case of
  [Structural Specification §11.2](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure).
  The proof discharges the ordering condition explicitly and uses
  the verified structural checker for the remaining finite checks.
  No example contains a literal. Any datatype map with the standard
  names suffices, and a concrete map with those names exists.
* [ProfileOverlapTests](../formal/lean4/L4Factoidal/OWL/ProfileOverlapTests.lean)
  constructs a family for every predicate on profiles. The theorem
  `inclusion_iff` proves that universal implication of membership
  between two profiles holds exactly when they are identical.
  `checked` proves agreement of the finite profile checker on these
  families. Eight executable checks exercise the individual rows.

These witnesses start at the structural level. The example syntax
above illustrates the axioms. This proof makes no claim about a
particular parser or the RDF graph mapping.

## What differs between the two editions?

[ProfileCharacteristics](../formal/lean4/L4Factoidal/OWL/ProfileCharacteristics.lean)
compares the characteristic productions in the
[2009](https://www.w3.org/TR/2009/REC-owl2-profiles-20091027/#Axioms_3)
and [2012](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Axioms_3)
Recommendations. The comparison covers the earlier references both
before and after XSD 1.1 became a Recommendation.

1. The 2009 RL grammar in §6.3 defines `ReflexiveObjectProperty`.
   No alternative of `ObjectPropertyAxiom` reaches it.
   Removing the definition in 2012 changes no such expansion.
2. In both editions §§4.2.5 and 6.3 print no vertical bar between
   `AsymmetricObjectProperty` and `TransitiveObjectProperty`.
   Read literally, they form an ordered pair in one alternative.
   The existing structural grammar reads them as two alternatives,
   consistent with the separate axiom types of the Structural
   Specification. Lean compares both readings. They differ for
   these two individual RL productions. A comparison of full token
   streams with different groupings would be a further question.
3. The QL feature overview mentions irreflexivity. The lists of
   alternatives in §§3.2.5 and 6.2 omit it. The structural definitions
   follow those productions.

The table uses the chain form of transitivity and contains no
asymmetry axiom. `Overlap.characteristic` proves that either reading
gives the same local result on each characteristic used here.
The full profile result uses the 2012 definitions. The comparison
does not extend all profile or DL requirements to 2009.

## Checker obligations

[OWL 2 Conformance §2.2.1](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
assigns the RL checker the Full input class. Given valid RDF/XML
mapping to any of the eight DL families, `rl_domain` establishes the
semantic input condition even in rows outside the RL profile.
This leaves implementation capability, rule completeness and actual
answers as separate questions. No result here adds a catalogue pass.

## Reproduction

Run from `formal/lean4` with the repository toolchain.

```bash
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.ProfileOverlapTests
```

The targeted build completed 1,575 jobs for 414 targets. The Lean
hygiene check read 5,805 axiom reports and passed. The foundation
gate and its 17 tests passed with no new exceptions. The separate
tail recursion check still reports the same 102 declarations.
The repository as a whole was not rebuilt.
