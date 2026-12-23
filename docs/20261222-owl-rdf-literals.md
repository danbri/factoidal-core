# RDF 2004 literals and OWL restriction witnesses

22 December 2026

The [OWL 2 RDF-Based review](20261222-owl-rdf-expanded-model.md#catalogue-results)
now accepts evidence on graphs containing literal objects. The proofs
quantify over both RDF 2004 readings and both choices of the optional
multiple-property conditions. Model construction still needs the
[external parameters of the joint map](20261222-owl-rdf-expanded-model.md#quantifiers-and-assumptions).
The [Direct DL results](20261222-owl-direct-coverage.md) are separate.

## What the reader can tell us

An RDF 2004 graph is a **set of statements**. Its projection into the
reader's shared graph is a direct image, which need not be injective.
For example, a bare string, the same text explicitly typed as
`xsd:string`, or a set containing both statements can all produce
the same singleton. An implementation that guesses one of these can
make an unjustified inference about vocabulary coverage.

* [AliasProjection](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasProjection.lean)
  retains the original guard for unique recovery and adds a weaker
  compatibility test. Every accepted finite presentation has a 2004
  preimage. Each compatible preimage is valid under the stated syntax
  assumptions. Directional strings and triple terms remain outside
  this bridge. The input IRI and language checks are sufficient for
  the chosen parameters. They do not certify RFC conformance.
* [SharedLiteral](../formal/lean4/L4Factoidal/OWL/RdfBased/SharedLiteral.lean)
  proves that covered objects with the same projected literal have
  the same denotation at the joint map when the ambiguity guard
  succeeds. The string case needs an XML 1.0 text check. The proof
  preserves the difference between syntactic identity and equality
  of values. It does not presume that a vocabulary containing one
  spelling contains the other.
* [ProjectedSequence](../formal/lean4/L4Factoidal/OWL/RdfBased/ProjectedSequence.lean)
  recovers a semantic sequence of the same length from any finite
  reading. It uses one blank-node assignment and the literal values
  of the actual statements. It needs neither a unique traversal nor
  a choice of syntax for an ambiguous item.

The new clients prove a result for **every** preimage. They also
establish existence of preimages to exclude an empty quantification.
Their congruence lemmas use equality of membership for each graph.
The harness rechecks successful decisions after reversing and doubling
each presentation. RDF/XML parsing, catalogue interpretation and the
execution of the searches are outside the kernel proofs.

## Which results use which assumptions?

| Client | Sufficient evidence | Important limit |
|---|---|---|
| [VocabularyCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/VocabularyCheck.lean) | Mandatory vocabulary facts, existing empty-list expressions and selected assertions copied under one assignment | These consequences hold for arbitrary admissible maps. No general comprehension principle is needed. |
| [MaximumNumerals](../formal/lean4/L4Factoidal/OWL/RdfBased/MaximumNumerals.lean) | The numeric reading in the joint map equals an exact natural number | Different spellings and datatype names can denote the same bound. A Boolean true cannot supply the number one. |
| [MaximumCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/MaximumCheck.lean) | One filler violates maximum zero. Two fillers at maximum one co-denote. | Qualification by a class requires membership for the relevant fillers. Positive entailment does not decide consistency of the premise. |
| [DistinctMaximum](../formal/lean4/L4Factoidal/OWL/RdfBased/DistinctMaximum.lean) | More than the bound in pairwise different qualifying fillers | A greedy search can miss a witness. Syntactically distinct names alone do not prove inequality. |
| [SharedValueCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/SharedValueCheck.lean) | Shared objects for an inverse functional property or for every property on a key list | The two subjects must belong to the key class. Each position may have its own shared object. A difference assertion can turn the equality into a contradiction. |
| [JointRestrictionCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/JointRestrictionCheck.lean) | A mapped base and a nonempty finite reading of its restriction list | Relies on the printed guard in Table 5.7. This settles the float fixture independently of the facet bounds and rounding. |

The [lexical check](../formal/lean4/L4Factoidal/OWL/RdfBased/JointReadable.lean)
and [vocabulary proof](../formal/lean4/L4Factoidal/OWL/RdfBased/ProjectedLiterals.lean)
supply the premises for [AliasJointData](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasJointData.lean).
The check handles a subset of the legal forms, including numeric,
Boolean, string, date and URI examples. It leaves XML, binary, some
language-sensitive forms and some floating-point inputs undecided.
A failed lexical check makes no assertion of inconsistency.

[AliasData](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasData.lean) verifies
proposed assignments on every triple. In this model a fresh property
can denote the full data relation. Another proposal gives two different
individuals the denotations of `owl:Thing` and `owl:Nothing` and allows
the full object relation. These are candidate choices. The proof
checks every use of the names, including non-predicate occurrences.
Annotations and axioms may have universal class extensions, annotation
properties may comprise all properties, and labels and comments may
have all literal values as objects. All these choices are local to
the [expanded witness](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Interpretation.lean).

## What changes with comprehension?

The [Recommendation's Appendix 8](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Appendix:_Comprehension_Conditions_.28Informative.29)
is informative. [ComprehensionRestrictions](../formal/lean4/L4Factoidal/OWL/RdfBased/ComprehensionRestrictions.lean)
states the additional conditions of Tables 8.4–8.6 separately, including
the two optional nonempty multiple-property rows. The self row uses
the typed Boolean true. Its application to a 2004 vocabulary makes
coverage explicit. Table 8.5 uses one finite sequence with simultaneous
facet-value edges. Table 8.6 asks for an inverse of every property.
None of these hypotheses was added to Definition 4.2.

Eight more cases have models of the premise and countermodels to
the positive entailment task under the formalised normative clauses.
All eight conclusions require an `owl:onProperty` edge. The constructed
interpretation has none. This is independent of the previous
[eight list cases](20261222-owl-rdf-name-models.md).

| Catalogue case | Status |
|---|---|
| bnode2somevaluesfrom | Approved |
| New-Feature-DataQCR-001 | Approved |
| New-Feature-ObjectQCR-001 | Approved |
| New-Feature-SelfRestriction-002 | Approved |
| WebOnt-FunctionalProperty-005 | Proposed |
| WebOnt-I5.24-003 | Approved |
| WebOnt-I5.26-009 | Approved |
| WebOnt-I5.26-010 | Approved |

For example, an individual with an outgoing property edge satisfies
the existential membership condition **if** the corresponding
restriction exists. The `someValuesFrom` row of Table 8.4 supplies a
restriction resource. The
normative implication in Table 5.6 constrains every such resource.
The distinction matters when the conclusion itself asserts the
existence of an anonymous restriction. For the [transcribed graph pair](../formal/lean4/L4Factoidal/OWL/RdfBased/RestrictionWitnessTests.lean)
in `bnode2somevaluesfrom`, Lean proves both the implication under
this one additional row and a counterexample at the joint map under the normative
conditions. The counterexample uses a fixed assignment independent
of the search. It does not supply a second catalogue result.
The [full Table 8.4 assumption](20261222-owl-comprehension-scope.md#table-84-alone)
would exclude all interpretations.

There is a separate reason to keep these hypotheses explicit.
[The Table 8.5 control](../formal/lean4/L4Factoidal/OWL/RdfBased/ComprehensionRestrictionTests.lean)
uses the admissible length zero of `xsd:hexBinary`. Table 8.5 would give
a nonempty restriction sequence. At the joint map this contradicts the
[consequence of the printed Table 5.7](20261222-owl-rdf-datatype-models.md#consequences-that-distinguish-the-semantics).
The proof needs no general existence assumption for lists. It applies
to this formalisation and map, without making a claim about every
possible datatype map or the intentions of the Working Group. Adding
all of Appendix 8 to gain catalogue matches would invalidate the
model comparison.

## Verification on the pinned catalogue

Compared with `84a2d5121`, both replays retained every previous
definite result and its evidence. The universal rules added two
positive entailments. At the joint map, the new evidence added
23 consistencies, five inconsistencies and seven positive entailments.
It also identified eight further disagreements. The
[combined audit](20261222-owl-rdf-expanded-model.md#catalogue-results)
counts each pair of test IRI and task type once. The example review
with substitute meanings retained its 76 matches and four
disagreements and contributes no credit.

The focused build completed 674 jobs with 33 warnings from unchanged
modules. The hygiene check passed on 2,236 axiom reports. The
import gate checked 227 independent modules, including
the new informative predicates. The 59 allowed legacy exceptions and
the list of 30 pre-existing unreachable modules were unchanged.
The 17 foundation tests and 39 OWL catalogue audit tests passed.
These regression checks preserve disagreements as well as matches.
The strict Direct DL audit on the saved input logs still fails.
See the [compatibility report](20261222-owl-compatibility.md) for the
separate denominators and limitations.
