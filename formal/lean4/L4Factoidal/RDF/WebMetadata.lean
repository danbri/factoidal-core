import L4Factoidal.RDF.GraphIndex

namespace L4Factoidal.RDF.WebMetadata

/-- Canonicalise the Schema.org namespace in extracted metadata. Match the
authority boundary, leaving lookalike hosts and paths on other sites alone. -/
def schemaHttps (iri : String) : String :=
  if iri == "http://schema.org" then "https://schema.org"
  else if iri.startsWith "http://schema.org/" ||
          iri.startsWith "http://schema.org#" ||
          iri.startsWith "http://schema.org?" then
    "https" ++ (iri.drop 4).toString
  else iri

theorem schemaHttps_other (iri : String)
    (bare : (iri == "http://schema.org") = false)
    (path : iri.startsWith "http://schema.org/" = false)
    (fragment : iri.startsWith "http://schema.org#" = false)
    (query : iri.startsWith "http://schema.org?" = false) :
    schemaHttps iri = iri := by
  simp [schemaHttps, bare, path, fragment, query]

private def schemaIri (iri : WfIri) : WfIri :=
  let canonical := schemaHttps iri.val
  if h : isIri canonical then ⟨canonical, h⟩ else iri

private def schemaSubject : Subject → Subject
  | .iri iri => .iri (schemaIri iri)
  | .bnode id => .bnode id

private def schemaLiteral (literal : WfLiteral) : WfLiteral :=
  let canonical := { literal.val with datatype := schemaIri literal.val.datatype }
  if h : literalWf canonical then ⟨canonical, h⟩ else literal

theorem schemaLiteral_lexicalForm (literal : WfLiteral) :
    (schemaLiteral literal).val.lexicalForm = literal.val.lexicalForm := by
  dsimp only [schemaLiteral]
  split <;> rfl

private def wrapTerms : List (Subject × WfIri) → Term → Term
  | [], term => term
  | (subject, predicate) :: rest, term =>
    wrapTerms rest (.tripleTerm subject predicate term)

private def schemaTermLoop (frames : List (Subject × WfIri)) : Term → Term
  | .iri iri => wrapTerms frames (.iri (schemaIri iri))
  | .bnode id => wrapTerms frames (.bnode id)
  | .literal literal => wrapTerms frames (.literal (schemaLiteral literal))
  | .tripleTerm subject predicate object =>
    schemaTermLoop ((schemaSubject subject, schemaIri predicate) :: frames) object

/-- Apply the web extraction policy to one triple, including RDF 1.2 triple
terms. Extraction itself can still use the RDF 1.1 mode. -/
def schemaTriple (triple : Triple) : Triple :=
  ⟨schemaSubject triple.s, schemaIri triple.p, schemaTermLoop [] triple.o⟩

/-- Canonicalise and collect identical triples once, retaining first occurrence
order. Different values for the same predicate remain distinct. -/
def schemaGraph (graph : Graph) : Graph :=
  Graph.unionFast [] (graph.map schemaTriple)

#guard schemaHttps "http://schema.org/name" == "https://schema.org/name"
#guard schemaHttps "http://schema.org" == "https://schema.org"
#guard schemaHttps "http://schema.org#name" == "https://schema.org#name"
#guard schemaHttps "http://schema.org?x=name" == "https://schema.org?x=name"
#guard schemaHttps "http://schema.org.example/name" == "http://schema.org.example/name"
#guard schemaHttps "https://schema.org/name" == "https://schema.org/name"
#guard schemaHttps "http://example.org/schema.org/name" == "http://example.org/schema.org/name"

#print axioms schemaHttps_other
#print axioms schemaLiteral_lexicalForm

end L4Factoidal.RDF.WebMetadata
