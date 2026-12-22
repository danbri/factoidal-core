# Language tags in RDF and OWL 2, 22 December 2026

**The same spelling can have different standing in RDF and OWL.**
RDF 1.1 Concepts §3.3 requires a BCP 47 well-formed language tag.
OWL 2 Structural Specification §2.3 and rdf:PlainLiteral §2 name the
`langtag` production. A tag consisting entirely of private use, such
as `x-private`, passes the RDF reader and fails the OWL production.
The OWL Functional Syntax reader previously accepted any nonempty
token of the right character classes.

## Independent definitions and scope

The [BCP 47 grammar](../formal/lean4/L4Factoidal/RDF/Bcp47.lean)
separates the named production, the enclosing `Language-Tag` grammar,
and the requirements for a well-formedness processor. The
[spelling lemmas](../formal/lean4/L4Factoidal/RDF/Bcp47Spelling.lean)
prove that the productions already imply the nonempty ASCII spelling
condition, including the hyphens between subtags.
See [RFC 4646](https://www.rfc-editor.org/rfc/rfc4646#section-2.1)
and [RFC 5646](https://www.rfc-editor.org/rfc/rfc5646#section-2.1),
especially §2.2.9 of each.

| Spelling | Ordinary production, either edition | 2006 well-formed processor | 2009 well-formed processor |
|---|---|---|---|
| `fr-CA` | Yes | Yes | Yes |
| `x-private` | No | Yes | Yes |
| `i-Klingon` | No | With its registration | Yes |
| `zh-min-nan` | Yes | Yes | Yes |
| `a-value` | No | No for an actual registry | No |
| `en-a-xx-A-zz` | Yes | No | Yes |
| `en-a-xx-x-A-zz` | Yes | Yes | Yes |

The 2006 ABNF alone admits the shape `a-value`. Section 2.2.6
explicitly excludes it as an unregistered singleton at the start
of a tag. The 2006 well-formed processor takes an external predicate
for grandfathered registrations. Its caller must supply a genuine
snapshot keyed by lowercase spelling. A predicate accepting arbitrary
strings can make the 2006 check accept those strings. The 2009
production enumerates the grandfathered tags itself. Neither processor
implements registry validity, canonical tag selection or BCP 47
matching. The two editions differ on repeated extension singletons.
In particular, the OWL reading here follows the named ABNF production
even in that corner case.

[DirectLanguageTag](../formal/lean4/L4Factoidal/OWL/DirectLanguageTag.lean)
defines the string value relation on the shared literal carrier.
`DenotesForm` requires a separately supplied tag to match the grammar
in its own right. The theorem `denotesForm_iff` relates this definition
to the expanded lexical form. For example, a tag field containing
`x@en` must fail even though the expansion of text `v` with that field
is `v@x@en`, a valid explicit form denoting the text `v@x` in English.

The [processor relation](../formal/lean4/L4Factoidal/OWL/PlainLiteralPolicy.lean)
models the MAY in [rdf:PlainLiteral §2](https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/#Syntax).
Suppose a registry snapshot reports an unregistered subtag in
`en-fubar`, the example in the Recommendation. A processor may
accept the value or refuse the tag. The string still has exactly
one denotation. For text and for a tag without unregistered subtags,
this particular permission does not allow refusal. Other sources of
failure, such as a document syntax error, are separate.

These definitions are reachable from
[the specification entry point](../formal/lean4/L4Factoidal/Spec.lean).
The entry point does not import the readers below.

## Executable clients and theorems

* [Bcp47Check](../formal/lean4/L4Factoidal/RDF/Bcp47Check.lean)
  proves two-way agreement for all input strings. The
  [boundary lemmas](../formal/lean4/L4Factoidal/RDF/Bcp47Order.lean)
  show where each run must stop. The
  [suffix proof](../formal/lean4/L4Factoidal/RDF/Bcp47Suffix.lean)
  covers any number of extensions and the optional private-use tail.
  [RDF.LangTag](../formal/lean4/L4Factoidal/RDF/LangTag.lean)
  uses this reader and proves `isWellFormedLangTag_iff` for RFC 5646.
* [FunctionalSyntax](../formal/lean4/L4Factoidal/OWL/FunctionalSyntax.lean)
  proves acceptance of a string token followed by a language token
  exactly when the latter matches `langtag`. Its other theorem
  preserves the original tag spelling in the lexical form. These
  results assume the stated tokens. Tokenisation, complete grammar
  checking and ontology-level DL conformance remain separate.
* [DirectStringCheck](../formal/lean4/L4Factoidal/OWL/DirectStringCheck.lean)
  proves exact decoding for `xsd:string` and `rdf:PlainLiteral`,
  including failure. It separates at the last `@` and lowercases
  only the tag. [PlainLiteralReader](../formal/lean4/L4Factoidal/OWL/PlainLiteralReader.lean)
  proves the two modes realise exactly the permitted outcomes at
  each input if the subtag lookup is correct for the chosen snapshot.
  No live registry is queried.
* [JointTagCheck](../formal/lean4/L4Factoidal/OWL/JointTagCheck.lean)
  proves agreement with the assembled datatype map and with the
  relation on the original fields. `expanded` concerns the lexical
  mapping alone. Use `read` to check the abbreviation as well.
  The scope checker can now discharge tag obligations when the map
  uses either BCP 47 edition. It is sufficient for logical scope.
  It makes no completeness claim about other datatypes.
* [JointLiteralScope](../formal/lean4/L4Factoidal/OWL/JointLiteralScope.lean)
  requires evidence on the original tag even when expansion ends
  in `@`. This closes an accidental route through the untagged
  branch. The [regressions](../formal/lean4/L4Factoidal/OWL/JointTagCheckTests.lean)
  cover the empty tag, embedded and trailing `@`, an unsupported
  direction, and both explicit and abbreviated forms.

## Evidence

The reader comparison used the previous version in commit
`74dd3e2cb` and the new Lean code compiled with `leanc -O2`. All
234,256 generated four-subtag inputs agreed. They used a fixed
22-element alphabet of strings including empty, punctuation,
non-ASCII, numeric and overlong examples. Five alternating runs
over the same 16 examples repeated 10,000 times gave median times
of 269 ms before and 262 ms after. These are local regression
measurements. The general agreement proof is between the **new**
reader and the independent grammar.

[LangTagReview](../formal/lean4/Harness/LangTagReview.lean) reads
the pinned RDF 1.2 N-Triples manifest. All 29 syntax outcomes matched,
including seven direction cases. The same overlong subtag in
`ntriples-langdir-bad-4` produced a syntax error in the RDF 1.2
reader and a retained triple with a warning in the RDF 1.1 reader.
The warning behaviour is a Factoidal reader policy.

## Replaying this change

From `formal/lean4` use the following targets for the tag and string
proofs and the direct consumers checked here.

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.RDF.Bcp47Tests \
  L4Factoidal.Syntax.LangTagWarnings L4Factoidal.Syntax.NTriples \
  L4Factoidal.RDF.LiteralValue L4Factoidal.RDF.TermJson \
  L4Factoidal.Wikidata.Language L4Factoidal.RML.ValidateTests \
  L4Factoidal.RDB2RDF.R2RMLTheorems L4Factoidal.OWL.PlainLiteralReader \
  L4Factoidal.OWL.FunctionalSyntaxTests L4Factoidal.OWL.JointTagCheckTests \
  L4Factoidal.OWL.DirectLanguageTagTests L4Factoidal.OWL.JointScopeTests \
  L4Factoidal.OWL.JointScopeRefusalTests L4Factoidal.OWL.StringSemanticsTests \
  Harness.Manifest
lake env lean Harness/LangTagReview.lean
```

The [foundation manifest](../foundation/manifest.toml) classifies the
tag reader and the RML mapping and model modules that depend on it as
clients. The import gate counts 241 independent modules, 44 clients
and 119 legacy modules, with the same 59 legacy exceptions. All 17
foundation controls and 93 OWL audit controls passed. The repository
reachability gate still reports 30 older modules outside the build
roots. The new modules are all reachable.

The [grammar audit](20261222-owl-grammar-scope.md) provides the
catalogue commands and distinguishes the results for arbitrary
datatype parameters from those requiring grammar laws. Its checker
continues to quantify over arbitrary language-tag meanings. The
separate `JointTagCheck.on_parameters` theorem allows the more
specific BCP 47 interpretation. Neither permits an invalid XML
literal merely because the same input has a valid language tag.

## Results on the pinned OWL export

The Functional Syntax, RDF/XML header and mapping replays reproduced
the earlier logs byte for byte. All four checked tables (alignment,
validity, scope and the five-row grammar supplement) matched. The
catalogue, family and witness checks passed. The two strict scope
checks still exit with status 1.

* Direct DL has 103/103 Functional Syntax and 364/385 normative
  RDF/XML answer matches. The [20 missing RDF/XML readings](20261222-owl-input-conditions.md)
  and the [model for case 909](20261214-owl-direct-909.md) remain.
  Of 411 tasks, 386 have support in every normative form for arbitrary
  external datatype parameters. With the XML and pattern laws the
  number is 390. Neither of these results establishes full DL
  conformance.
* The RL closure replay matched 126/126 labels. Among the 102
  Approved matches, 60 were consistency or negative answers without
  a required model. See the [compatibility review](20261222-owl-compatibility.md)
  for the separate RDF-Based review, which was not rerun here.

The final focused build completed 638 jobs and the hygiene scanner
found no unexpected axioms in its 1,980 reports. The source scan
covered 3,280 Lean files. An earlier broader build was interrupted
while compiling unrelated storage dependencies. The optional
term-dictionary and SPARQL canonicalisation targets from that build
were not completed. The full repository and full W3C script were not
run.
