# RDF graph set boundary tests

[factoidal#971](https://github.com/danbri/factoidal/issues/971) tracks making RDF
graph set semantics a type invariant. The npm tests in
`npm/factoidal/test/rdf-set-boundaries-971.test.mjs` check cardinality and term
identity across six readers, SPARQL query and update, RDF/JS quad operations,
blank-node scoping and merge, RDFS and OWL RL closure, SHACL and ShEx validation,
and the RDF 1.2 triple-term round trip.

The combined run with the four existing graph set, merge, graph-name and
literal identity test files gave 70 passes and two TODO failures. The Node 22
run used the WASM from `build-92fc7ebec4e5-web` with SHA-256
`3e51181d84dad3f780bbe68ac4205b0da4df274fd36af561751a7050cc8ca91a`.

When two named graphs share a triple, the Turtle and RDF/XML writers each
emit two copies after implicit flattening. These are valid encodings of
the same RDF graph. The readers remove the repetition, so round-trip
cardinality misses the writer defect. The tests check the raw written
occurrences and the reparsed graph count independently.
