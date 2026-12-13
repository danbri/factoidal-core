/-
Shared RDF term and triple data for the specification modules.
RDF 1.1 Concepts §3 and the RDF 1.2 extension for base direction and
triple terms. Editions impose further restrictions on this carrier.
See https://www.w3.org/TR/rdf11-concepts/ and https://www.w3.org/TR/rdf12-concepts/.

The IRI predicate is a weak representation invariant, not full RFC 3987
validation. Lower-case tags are a canonical representation choice.
Literal term identity is separate from equality of denoted values.
-/
namespace L4Factoidal.RDF

/-! ## Blank nodes — RDF 1.1 Concepts §3.4 -/

/-- A blank node label: a locally-scoped identifier. -/
abbrev BNodeId := String

/-! ## IRIs — RDF 1.1 Concepts §3.2 -/

/-- An IRI, represented as a plain string. -/
abbrev Iri := String

/-- A minimal constraint shared by the term representations. -/
def isIri (s : String) : Bool :=
  !s.isEmpty && s.toList.contains ':'

/-- The shared carrier of IRIs in terms and predicate positions. -/
abbrev WfIri := { s : Iri // isIri s }

instance : Repr WfIri := ⟨fun s n => reprPrec s.val n⟩
instance : ToString WfIri := ⟨fun s => s.val⟩

/-- `rdf:langString` — the datatype of every (non-directional)
language-tagged literal. -/
def rdfLangString : WfIri :=
  ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#langString", rfl⟩

/-- `rdf:dirLangString` — RDF 1.2's datatype for a directional
language-tagged string (RDF 1.2 Concepts §3.3). -/
def rdfDirLangString : WfIri :=
  ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#dirLangString", rfl⟩

/-- IRI of the RDF XML literal datatype. -/
def rdfXMLLiteral : WfIri :=
  ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral", rfl⟩

/-! ## Base direction — RDF 1.2 Concepts §3.3 -/

/-- Base text direction of a directional language-tagged string. -/
inductive TextDirection where
  | ltr
  | rtl
  deriving Repr, DecidableEq

/-! ## Literals — RDF 1.1 Concepts §3.3 / RDF 1.2 Concepts §3.3 -/

/-- A literal: lexical form + datatype IRI + (for language-tagged
strings) a language tag + (RDF 1.2, for `rdf:dirLangString` only) a
base direction. `literalWf` constrains combinations of these fields. -/
structure Literal where
  lexicalForm : String
  datatype    : WfIri
  langTag     : Option String
  direction   : Option TextDirection
  deriving DecidableEq

instance : Repr Literal :=
  ⟨fun l n => reprPrec (l.lexicalForm, l.datatype.val, l.langTag) n⟩

/-- The shared representation normalises language tags to lower case.
This is a constraint on the representation, not a claim that all editions
identify all spellings. See https://github.com/danbri/factoidal/issues/1001. -/
def langTagCanonical (t : String) : Bool :=
  t.toList.all (fun c => !c.isUpper)

/-- The three-way well-formedness rule (RDF 1.2 extension of RDF 1.1's
"language tag iff `rdf:langString`"):
  * no tag, no direction  ↔ datatype is neither langString nor dirLangString
  * tag, no direction     ↔ datatype is `rdf:langString`
  * tag and direction     ↔ datatype is `rdf:dirLangString`
  * direction without tag — always ill-formed.
A tag must also be in its canonical (lower-case) spelling,
`langTagCanonical`. -/
def literalWf (l : Literal) : Bool :=
  match l.langTag, l.direction with
  | none,   none   => l.datatype != rdfLangString && l.datatype != rdfDirLangString
  | some t, none   => l.datatype == rdfLangString && langTagCanonical t
  | some t, some _ => l.datatype == rdfDirLangString && langTagCanonical t
  | none,   some _ => false

/-- A well-formed literal — what `Term.literal` actually carries. -/
abbrev WfLiteral := { l : Literal // literalWf l }

instance : Repr WfLiteral := ⟨fun l n => reprPrec l.val n⟩

/-! ## RDF terms — RDF 1.1 Concepts §3 / RDF 1.2 Concepts §3 -/

/-- A triple's subject: an IRI or a blank node, never a literal
(RDF 1.1 Concepts §3.1). Non-recursive; declared before `Term`
because RDF 1.2's triple-term constructor uses it. -/
inductive Subject where
  | iri   (i : WfIri)
  | bnode (b : BNodeId)
  deriving DecidableEq, Repr

/-- An RDF term: IRI, blank node, literal, or — RDF 1.2 — a triple
term `<<( s p o )>>`. The triple term bakes in two RDF 1.2
constraints structurally: its subject is a `Subject` (never a
literal) and its predicate is an IRI. Only the object slot recurses. -/
inductive Term where
  | iri        (i : WfIri)
  | bnode      (b : BNodeId)
  | literal    (l : WfLiteral)
  | tripleTerm (s : Subject) (p : WfIri) (o : Term)
  deriving DecidableEq, Repr

/-! ## XSD term-algebra constants -/

def xsdString  : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#string", rfl⟩
def xsdInteger : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#integer", rfl⟩
def xsdDecimal : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#decimal", rfl⟩
def xsdDouble  : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#double", rfl⟩
def xsdBoolean : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#boolean", rfl⟩

/-- Convenience constructor: a plain string literal (RDF 1.1 assigns
`xsd:string` to un-tagged, un-typed literals). -/
def Literal.string (lex : String) : WfLiteral :=
  ⟨{ lexicalForm := lex, datatype := xsdString,
     langTag := none, direction := none }, rfl⟩

/-! ## Triples — RDF 1.1 Concepts §3.1 -/

/-- A triple: subject, predicate (always an IRI), object. -/
structure Triple where
  s : Subject
  p : WfIri
  o : Term
  deriving DecidableEq, Repr

/-- Coerce a term into a subject; literals and triple terms have no
subject form. -/
def Term.toSubject? : Term → Option Subject
  | .iri i   => some (.iri i)
  | .bnode b => some (.bnode b)
  | _        => none

/-- View a subject as a term. -/
def Subject.toTerm : Subject → Term
  | .iri i   => .iri i
  | .bnode b => .bnode b

end L4Factoidal.RDF
