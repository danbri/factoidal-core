/-
Implementation checks for the explicit Diff text in parsed SELECTs.
A parse failure, an unsupported form and a successful empty result
are separate outcomes. Only the first two editions of Diff coincide.
-/
import L4Factoidal.SPARQL.OptionalQuery
import L4Factoidal.SPARQL.Parser

namespace L4Factoidal.SPARQL.OptionalQuery.Tests
open L4Factoidal.RDF BagSpec

private inductive Result where
  | parseError | notSelect | unsupported | serviceError
  | rows (bound : List Bool)
  deriving BEq, Repr

/-- One Boolean per solution indicating whether ?y has a binding. -/
private def run (ed : DiffText) (text : String) (ds := Dataset.empty)
    (grammar := SparqlVersion.v11) (policy := EbvVersion.v11) : Result :=
  match parseSparql text none grammar with
  | .error _ => .parseError
  | .ok q =>
    match select ed {ebvVersion := policy} ds q with
    | .ok (_, rows) => .rows (rows.map fun row => (row.lookup "y").isSome)
    | .error .expectedSelect => .notSelect
    | .error .unsupportedExists => .unsupported
    | .error (.service _) => .serviceError

private def query (right : String) : String :=
  "SELECT ?x ?y WHERE { VALUES ?x { 1 1 } OPTIONAL { " ++ right ++ " } }"

private def missing := "VALUES ?y { 2 } FILTER (?missing > 0)"
private def both (s : String) (bs : List Bool) : Bool :=
  run .rec11 s == .rows bs && run .wd12 s == .rows bs

#guard run .rec10 (query missing) == .rows []
#guard run .rec11 (query missing) == .rows []
#guard run .wd12 (query missing) == .rows [false,false]
#guard run .rec11 (query missing) .empty .v12 .v12 == .rows []
#guard run .wd12 (query missing) .empty .v12 .v12 == .rows [false,false]
#guard both (query "VALUES ?y { 2 2 } FILTER (?y > 0)") [true,true,true,true]
#guard both (query "VALUES ?y { 2 2 } FILTER (?y < 0)") [false,false]
#guard both (query "VALUES ?y {} FILTER (?missing > 0)") [false,false]
#guard both (query "VALUES ?x { 9 } FILTER (?missing > 0)") [false,false]
#guard both (query "VALUES ?y { 2 3 } FILTER (?y = 3 || ?missing > 0)") [true,true]

private def mixed := query "VALUES ?y { 2 3 } FILTER (?y = 2 && ?missing > 0)"
#guard run .rec11 mixed == .rows []
#guard run .wd12 mixed == .rows [false,false]

-- The implementation preserves traversal order ahead of any slice.
#guard both "SELECT ?y WHERE { VALUES ?x { 1 2 3 } OPTIONAL { VALUES ?y { 2 } FILTER (?x = ?y) } }"
  [false,true,false]

private def nested := "SELECT ?y WHERE { { " ++ query missing ++ " } BIND (1 AS ?y2) }"
#guard run .rec11 nested == .rows []
#guard run .wd12 nested == .rows [false,false]

private def inside := "SELECT ?y WHERE { VALUES ?y { 1 } FILTER EXISTS { VALUES ?x { 1 } OPTIONAL { "
  ++ missing ++ " } } }"
#guard run .rec11 inside == .rows []
#guard run .wd12 inside == .rows [true]

private def named : Dataset :=
  ⟨[], [⟨.iri ⟨"urn:g", rfl⟩, [⟨.iri ⟨"urn:s", rfl⟩, ⟨"urn:p", rfl⟩, .iri ⟨"urn:o", rfl⟩⟩]⟩]⟩
private def graphQuery :=
  "SELECT ?y FROM NAMED <urn:g> WHERE { GRAPH <urn:g> { OPTIONAL { ?x <urn:p> ?y FILTER (?missing > 0) } } }"
#guard run .rec11 graphQuery named == .rows []
#guard run .wd12 graphQuery named == .rows [false]
#guard run .rec11 (query "SERVICE <urn:missing> { ?x ?p ?y }") == .serviceError
#guard run .wd12 (query "SERVICE <urn:missing> { ?x ?p ?y }") == .serviceError
#guard both (query "SERVICE SILENT <urn:missing> { ?x ?p ?y }") [false,false]

-- No implicit change of mode in postprocessing or a nested query.
#guard run .rec11 "ASK WHERE {}" == .notSelect
#guard run .rec11 "SELECT (EXISTS { ?x ?p ?o } AS ?y) WHERE {}" == .unsupported
#guard run .rec11 "SELECT * WHERE { { SELECT (EXISTS { ?x ?p ?o } AS ?y) WHERE {} } }" == .unsupported
#guard run .rec11 (query "FILTER EXISTS { SERVICE <urn:missing> { ?x ?p ?y } }") == .unsupported

end L4Factoidal.SPARQL.OptionalQuery.Tests
