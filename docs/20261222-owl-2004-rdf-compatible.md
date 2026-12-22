# Two conflicts in the printed OWL 2004 RDF-compatible DL conditions

The [2004 Recommendation gives Direct Semantics precedence](https://www.w3.org/TR/2004/REC-owl-semantics-20040210/rdfs.html#note-correspondence)
where its DL accounts conflict. [OWL Test Cases §4.2.2](https://www.w3.org/TR/2004/REC-owl-test-20040210/#checkerConformance)
uses Direct Semantics for Lite and DL consistency checkers. The Full
checker uses RDF-compatible semantics with the Full conditions. The
following findings concern the text of §5.4 alone. They have no effect
on the OWL 2 results or the selection of a checker.

[RdfCompatible2004](../formal/lean4/L4Factoidal/OWL/RdfCompatible2004.lean)
transcribes the extra Full and DL conditions of §§5.3–5.4 and the
parts of §5.2 used in the proofs. A supplier provides the remaining
§5.2 interpretation conditions, datatype map and RDF satisfaction.
The table of disallowed URI references uses the exact 2004 names.
It is independent of OWL 2 declarations and reserved vocabulary.

## The list terminator

1. [§4.2](https://www.w3.org/TR/2004/REC-owl-semantics-20040210/mapping.html#disallowed_rdf_vocabulary)
   lists rdf:nil in the disallowed vocabulary from RDF. Its union
   with the disallowed OWL vocabulary still contains rdf:nil.
2. [§5.2](https://www.w3.org/TR/2004/REC-owl-semantics-20040210/rdfs.html#rdf_nil_rdf)
   puts the denotation of rdf:nil in IL, the set of lists. The entry
   occurs in the membership column of the table.
3. [§5.4](https://www.w3.org/TR/2004/REC-owl-semantics-20040210/rdfs.html#5.4)
   puts the denotation of every disallowed name outside the union of
   ten parts of the resource domain. That union includes IL.

The theorem `printed_conflict` combines the three statements. It needs
no triples in the input graph, pairwise disjointness or additional
axiomatic triples. The required vocabulary already contains rdf:nil.

## The empty enumeration

A second proof, `empty_conflict`, works even if the set of excluded
names is empty.

1. The zero-length case of the [§5.2 sequence definition](https://www.w3.org/TR/2004/REC-owl-semantics-20040210/rdfs.html#5.2)
   makes the denotation of rdf:nil a sequence over any set. In
   particular it is a sequence over IOT, the individuals, and over
   LV, the literal values.
2. The [comprehension row](https://www.w3.org/TR/2004/REC-owl-semantics-20040210/rdfs.html#comprehension_principles)
   for a sequence over IOT supplies a resource in IOC, the classes,
   with an owl:oneOf edge to that very list.
3. The further conditions on owl:oneOf applied to the same edge and
   the reading over LV require that resource to be in IDC, the datatypes.
4. §5.4 makes IOC and IDC disjoint.

The argument does not identify independently chosen witnesses. It
takes the printed sequence definition and the absence of a positive
length guard in those rows literally. Exempting rdf:nil from the
vocabulary exclusion alone leaves this second conflict.

## Scope of the conclusions

Under those assumptions the class of printed RDF-compatible DL
interpretations is empty. Lean proves that the associated consistency
predicate fails even for the empty collection and that its universal
entailment predicate holds vacuously. The mode is named `dlAsPrinted`
and is used only to study the clauses. No checker dispatches to it.
The [published errata](https://www.w3.org/2001/sw/WebOnt/errata#owl-semantics)
consulted for this review listed neither issue. The findings merit
independent standards review. No correction has been assumed.

The [controls](../formal/lean4/L4Factoidal/OWL/RdfCompatible2004Tests.lean)
show that the specific rows used in these arguments can coexist with
the §5.3 Full equalities, using a small projection. This supplies no
model of the remaining conditions. The theorem `full_document_iff`
relates the Full consistency obligation in [Conformance2004](../formal/lean4/L4Factoidal/OWL/Conformance2004.lean)
to satisfaction of the import closure in an eligible Full interpretation.
