# OWL 2 DL and profile membership on a selected reading, 23 December 2026

[Compatibility](20261222-owl-compatibility.md) ·
[Global restrictions](20261223-owl-global-restrictions.md) ·
[Input table](test-results/owl-direct-membership.tsv) ·
[Grammar laws](20261222-owl-grammar-scope.md)

For the additional Functional Syntax prefix checks and the separate
whole-test profile judgements, see the
[identification review](20261223-owl-profile-families.md#consequence-for-direct-dl).

**463 of 488 required input readings satisfy the modelled 2012 DL
conditions** on the joint datatype map under the stated XML and XSD
laws. The result concerns the structural family chosen by the reader.
It assumes faithful syntax and conversion. There are no additional
lexical premises for annotations on these 470 available readings.
The 18 remaining inputs have no available RDF/XML reading.

| Conditions at the chosen root | Functional Syntax, 103 | RDF/XML, 385 | Both, 488 | Excluded | Unavailable |
| --- | ---: | ---: | ---: | ---: | ---: |
| DL | 98 | 365 | 463 | 7 | 18 |
| EL | 56 | 146 | 202 | 268 | 18 |
| QL | 34 | 113 | 147 | 323 | 18 |
| RL | 63 | 130 | 193 | 277 | 18 |

The first three numerical columns count certified readings. The
profiles overlap. A judgement about a document would additionally
need the relevant syntax and parsing premises. Exclusion of one
mapping leaves other possible mappings open.

Four Functional Syntax readings fail [entity typing](20261223-owl-checker-domain.md).
Two RDF/XML readings fail the [arity condition](20261223-owl-family-syntax.md).
One further Functional Syntax premise, `FS2RDF-literals-ar`, fails the
[XML literal check](20261222-owl-grammar-scope.md). Its normative RDF/XML
premise was already unavailable. This explains why adding the lexical
checks changed the input count without changing the task count.

## What a task requires

We require every input of the task, in every normative form.
The last column also requires support for the logical answer and the
separate consistency obligations on the same map and readings.

| Conditions | All 411 tasks | Approved, 350 | With answer support, all 411 |
| --- | ---: | ---: | ---: |
| DL | 387 | 336 | 386 |
| EL | 116 | 97 | 116 |
| QL | 82 | 70 | 82 |
| RL | 123 | 105 | 123 |

The one DL disagreement is the [38-axiom reading of case 909](20261214-owl-direct-909.md).
The consistency proof and the Extracredit label remain in conflict.
The DL conditions do not resolve that disagreement. These rows cover
the Direct DL reasoning tasks, including cases whose profile labels are
negative or absent. A profile identification test can contain several
reasoning tasks and has a separate denominator.

## Proof and implementation

The specifications remain in [FamilyGlobal](../formal/lean4/L4Factoidal/OWL/FamilyGlobal.lean)
and [ProfileConditions](../formal/lean4/L4Factoidal/OWL/ProfileConditions.lean).
They concern arbitrary families of written ontologies. None of the new
clients is needed to import those definitions.

* [JointAnnotationScope](../formal/lean4/L4Factoidal/OWL/JointAnnotationScope.lean)
  collects sufficient lexical premises for each source. It traverses
  nested ontology annotations, annotations attached to axioms and the
  assertion values themselves. It checks the names in attached
  annotations. The structural report checks ontology annotation names.
* [JointFamily](../formal/lean4/L4Factoidal/OWL/JointFamily.lean) requires
  the written axiom set to be the root's axiom closure and the sources
  to be exactly those reachable. It uses the same reading for the
  logical check, the eleven structural checks and the profile grammar,
  annotations and any additional global restriction.
* [JointFamilyProofs](../formal/lean4/L4Factoidal/OWL/JointFamilyProofs.lean)
  supplies the remaining map conditions. `dl_sound` and `profile_sound`
  prove that a certified reading satisfies the respective conditions
  and an excluded one violates them. A pending result supplies neither
  conclusion. Supplying lexical evidence separately is possible through
  `dl_of_met`. Given the RDF/XML syntax premise and successful resolution,
  `dl_document` and `profile_document` supply a witness for the document
  predicates. The verdicts are invariant under changes of list presentation
  preserving the represented sets.

For example, [the two-source tests](../formal/lean4/L4Factoidal/OWL/JointFamilyTests.lean)
use an empty axiom closure. A nested ontology annotation on the child
contains a boolean literal. The family satisfies RL and fails EL and QL.
Replacing it with a tagged string leaves the finite check pending.
The `with_tag` theorem supplies DL evidence given a judgement about
the tag. Flattening the documents to the empty axiom set would have
lost the distinction.

The [datatype interpretation](../formal/lean4/L4Factoidal/OWL/RdfBased/JointDatatypes.lean)
has the 33 standard names. The [external laws](../formal/lean4/L4Factoidal/OWL/JointGrammarMap.lean)
are sufficient for the checks. Conformance of the external standards,
including complete XML and pattern languages, remains a separate
obligation. The implementation does not decide the entire language.

## Reproduction

Use the combined Direct logs described in the
[global restriction review](20261223-owl-global-restrictions.md#reproduction).

```sh
python3 -I tools/owl-scope-audit.py --log direct.log --membership-tsv |
  diff -u docs/test-results/owl-direct-membership.tsv -
python3 -I tools/owl-scope-audit.py --log direct.log --strict-dl
```

The diff was empty. The strict gate returned 1, as did the independent
logical checks. The [regression script](../tools/check-w3c-semantics.sh)
compares this table and the earlier results. The two Direct replays
reproduced every earlier observation. The selected Lean build completed
1,082 jobs including the new client proofs and examples. All 173
foundation and OWL audit controls passed. Hygiene checked 4,015
axiom reports and the foundation allowlist was unchanged.
