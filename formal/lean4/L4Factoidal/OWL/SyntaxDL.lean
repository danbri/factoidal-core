/-
L4Factoidal.OWL.SyntaxDL — the OWL 2 DL species checker.

Port of `formal/fstar/OWL2.SyntaxDL.fst` (648 lines). Given the RDF
graphs of a W3C OWL 2 test case's documents, decide whether the case is
within OWL 2 DL (`test:DL`) or only OWL 2 Full (`test:FULL`). Purely
syntax-directed over parsed triples. The graph boundary below checks
RDF 1.1 terms and supplies a duplicate-free enumeration determined by
the triple set. This is proved for the body checks, species verdicts and
ordered diagnostics. Shared blank-node scope within each input is assumed.
The remaining checks cover a subset of the reverse mapping and the
global restrictions.

## The scope note is the F\* module's, and it is measured

Its header says so, and it is worth carrying across rather than
paraphrasing: the species facet in the W3C corpus mixes two judging
eras, the OWL 1 WebOnt classification and the OWL 2 WG's
re-annotation. The checks below are the subset of the Mapping to RDF
Graphs reverse mapping and the Structural Specification global
restrictions "that the corpus actually discriminates on, validated
check-by-check against all 489 species-annotated cases in
`third_party/testing/owl/all.rdf` (323 species-DL, 166
species-FULL-only)".

Two graph-identical premise pairs carry opposite species verdicts
(`WebOnt-I5.5-005` against `WebOnt-I5.5-006`), so the facet covers the
CONCLUSION document too — which is why `speciesIsDl` takes five
arguments rather than one graph.

## Nine per-triple checks, plus three global ones

| # | Check |
|---|---|
| 1 | reserved-vocabulary subject — redefining a built-in |
| 2 | untyped or undeclared assertion predicate |
| 3 | `rdf:type` object discipline |
| 4 | `owl:onProperty` filler must be a property |
| 5 | object property with a literal object |
| 6 | literal datatype usable in DL |
| 7 | data-property `rdfs:range` and `owl:onDatatype` fillers |
| 8 | `rdf:List` node discipline — one `rdf:first`, one `rdf:rest` |
| 9 | a property other than `owl:topObjectProperty` strictly inside its own `owl:propertyChainAxiom` |

and, over the whole graph: illegal punning, non-simple properties under
a cardinality restriction, and the document header discipline.

## Entity keys

`"I" ++ iri` for IRIs and `"B" ++ label` for blank nodes, so one string
list covers both node kinds. Carried over unchanged: the punning check
reads the `"I"` prefix to skip blank-node keys, because a blank node
typed both `owl:Class` and `owl:Restriction` is legitimate.
-/
import L4Factoidal.RDF.GraphSet
import L4Factoidal.OWL.EntityVocabulary
import L4Factoidal.RDF.GraphDenotation
import L4Factoidal.RDF.Rdf11Terms
import Std.Data.HashMap
import Std.Data.HashSet

namespace L4Factoidal.OWL.SyntaxDL

open L4Factoidal.RDF

/-! ## The graph boundary

RDF Concepts §3. A document or union of documents contributes a set
of triples. Count each triple once. Use a fixed enumeration for the
checks below that inspect the first value or the order of diagnostics.
The ordering has no role in the meaning of a collection: its sequence
is given by rdf:first and rdf:rest. The OWL 2 mapping to RDF graphs
predates triple terms and directional literals.
-/

/-- Separate fields avoid ambiguities from delimiters inside lexical forms.
The entry for a triple term is unreachable after the RDF 1.1 check. -/
private def fields : Term → List String
  | .iri i => ["I", i.val]
  | .bnode l => ["B", l]
  | .literal l =>
      "L" :: l.val.lexicalForm :: l.val.datatype.val :: l.val.langTag.toList
  | .tripleTerm .. => []

private def rowKey (t : Triple) : List String :=
  (match t.s with | .iri i => ["I", i.val] | .bnode b => ["B", b]) ++ t.p.val :: fields t.o

private theorem fields_inj (x y : Term) (hx : x.isRdf11 = true) (hy : y.isRdf11 = true)
    (same : fields x = fields y) : x = y := by
  cases x <;> cases y <;>
    simp only [fields, Term.isRdf11, Option.isNone_iff_eq_none, List.cons.injEq] at hx hy same <;>
    try contradiction
  case iri.iri => exact congrArg Term.iri (Subtype.ext same.2.1)
  case bnode.bnode => exact congrArg Term.bnode same.2.1
  case literal.literal l k =>
    have dt := Subtype.ext (a1 := l.val.datatype) (a2 := k.val.datatype) same.2.2.1
    have tag : l.val.langTag = k.val.langTag := by
      have h := same.2.2.2
      cases hl : l.val.langTag <;> cases hk : k.val.langTag <;>
        simp_all only [Option.toList, List.cons.injEq, reduceCtorEq,
          and_true]
    apply congrArg Term.literal
    apply Subtype.ext
    exact (Literal.mk.injEq ..).mpr ⟨same.2.1, dt, tag, hx.trans hy.symm⟩
  all_goals simp at same

private theorem rowKey_inj (x y : Triple) (hx : x.o.isRdf11 = true) (hy : y.o.isRdf11 = true)
    (same : rowKey x = rowKey y) : x = y := by
  obtain ⟨s,p,o⟩ := x
  obtain ⟨s',p',o'⟩ := y
  cases s <;> cases s' <;> simp only [rowKey, List.cons_append, List.nil_append,
    List.cons.injEq] at same
  · exact Triple.mk.injEq .. |>.mpr ⟨congrArg Subject.iri (Subtype.ext same.2.1),
      Subtype.ext same.2.2.1, fields_inj _ _ hx hy same.2.2.2⟩
  · simp at same
  · simp at same
  · exact Triple.mk.injEq .. |>.mpr ⟨congrArg Subject.bnode same.2.1,
      Subtype.ext same.2.2.1, fields_inj _ _ hx hy same.2.2.2⟩

private abbrev Row := List String × Triple
private def withKey (t : Triple) : Row := (rowKey t, t)
private def precedes (x y : Row) : Bool := (compare x.1 y.1).isLE
private def rows (g : Graph) : List Row := (g.toSet.map withKey).mergeSort precedes

private theorem rows_sorted (g : Graph) :
    (rows g).Pairwise fun x y => precedes x y = true := by
  refine List.pairwise_mergeSort (le := precedes) ?_ ?_ (g.toSet.map withKey)
  · exact fun _ _ _ => Std.TransOrd.isLE_trans
  intro x y
  unfold precedes
  rw [Std.OrientedOrd.eq_swap (a := x.1) (b := y.1)]
  cases compare y.1 x.1 <;> rfl

private theorem rows_eq {g h : Graph} (same : GraphDen.ofList g = .ofList h)
    (ok : g.isRdf11 = true) (ok' : h.isRdf11 = true) : rows g = rows h := by
  refine List.Perm.eq_of_pairwise ?_ (rows_sorted g) (rows_sorted h) ?_
  · intro x y hx hy xy yx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hx)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hy)
    apply congrArg withKey
    apply rowKey_inj t u (List.all_eq_true.mp ok _ (Graph.toSet_sublist _ _ ht))
      (List.all_eq_true.mp ok' _ (Graph.toSet_sublist _ _ hu))
    apply Std.LawfulEqOrd.eq_of_compare
    change (compare (rowKey t) (rowKey u)).isLE = true at xy
    change (compare (rowKey u) (rowKey t)).isLE = true at yx
    rw [Std.OrientedOrd.eq_swap] at yx
    cases he : compare (rowKey t) (rowKey u) <;> rw [he] at xy yx <;> first | contradiction | rfl
  · have perm : g.toSet.Perm h.toSet := by
      apply (List.perm_ext_iff_of_nodup g.toSet_keyNodup.nodup h.toSet_keyNodup.nodup).mpr
      intro t
      rw [← Graph.mem_iff, ← Graph.mem_iff, Graph.mem_toSet, Graph.mem_toSet,
        Graph.mem_iff, Graph.mem_iff]
      exact GraphDen.ofList_eq_iff.mp same t
    exact (List.mergeSort_perm _ _).trans
      ((perm.map withKey).trans (List.mergeSort_perm _ _).symm)

/-- The enumeration for the OWL 2 species check. -/
def documentRows (g : Graph) : Option Graph :=
  if g.isRdf11 then some ((rows g).map Prod.snd) else none

theorem documentRows_congr {g h : Graph} (same : GraphDen.ofList g = .ofList h) :
    documentRows g = documentRows h := by
  have agree : g.isRdf11 = true ↔ h.isRdf11 = true := by
    simp only [Graph.isRdf11, List.all_eq_true, GraphDen.ofList_eq_iff.mp same]
  unfold documentRows
  by_cases ok : g.isRdf11 = true
  · rw [if_pos ok, if_pos (agree.mp ok), rows_eq same ok (agree.mp ok)]
  · rw [if_neg ok, if_neg (mt agree.mpr ok)]

theorem documentRows_spec {g out : Graph} (h : documentRows g = some out) :
    GraphDen.ofList g = .ofList out ∧ out.Nodup ∧ g.isRdf11 = true := by
  unfold documentRows at h
  split at h
  · rename_i ok
    have perm : ((rows g).map Prod.snd).Perm g.toSet := by
      have hp := (List.mergeSort_perm (g.toSet.map withKey) precedes).map Prod.snd
      simpa [rows, List.map_map, Function.comp_def, withKey] using hp
    cases h
    refine ⟨?_, perm.nodup_iff.mpr g.toSet_keyNodup.nodup, ok⟩
    apply GraphDen.ofList_eq_iff.mpr
    intro t
    rw [perm.mem_iff, ← Graph.mem_iff t g.toSet, Graph.mem_toSet, Graph.mem_iff]
  · contradiction

/-! ## Vocabulary -/

def nsOwl  : String := "http://www.w3.org/2002/07/owl#"
def nsRdf  : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def nsRdfs : String := "http://www.w3.org/2000/01/rdf-schema#"
def nsXsd  : String := "http://www.w3.org/2001/XMLSchema#"

def iriReserved (i : String) : Bool :=
  i.startsWith nsOwl || i.startsWith nsRdf || i.startsWith nsRdfs ||
  i.startsWith nsXsd

def rdfTypeP  : String := nsRdf ++ "type"
def rdfFirstP : String := nsRdf ++ "first"
def rdfRestP  : String := nsRdf ++ "rest"
def rdfNilI   : String := nsRdf ++ "nil"

def owlOntologyC    : String := nsOwl ++ "Ontology"
def owlClassC       : String := nsOwl ++ "Class"
def owlRestrictionC : String := nsOwl ++ "Restriction"
def owlObjPropC     : String := nsOwl ++ "ObjectProperty"
def owlDataPropC    : String := nsOwl ++ "DatatypeProperty"
def owlAnnPropC     : String := nsOwl ++ "AnnotationProperty"
def owlOntPropC     : String := nsOwl ++ "OntologyProperty"
def owlDataRangeC   : String := nsOwl ++ "DataRange"
def rdfsDatatypeC   : String := nsRdfs ++ "Datatype"

def owlImportsP        : String := nsOwl ++ "imports"
def owlPriorVersionP   : String := nsOwl ++ "priorVersion"
def owlOnPropertyP     : String := nsOwl ++ "onProperty"
def owlInverseOfP      : String := nsOwl ++ "inverseOf"
def owlIntersectionOfP : String := nsOwl ++ "intersectionOf"
def owlUnionOfP        : String := nsOwl ++ "unionOf"
def owlComplementOfP   : String := nsOwl ++ "complementOf"
def owlOneOfP          : String := nsOwl ++ "oneOf"
def owlEquivClassP     : String := nsOwl ++ "equivalentClass"
def owlOnDatatypeP     : String := nsOwl ++ "onDatatype"
def owlChainP          : String := nsOwl ++ "propertyChainAxiom"
def owlTopObjectP      : String := nsOwl ++ "topObjectProperty"
def rdfsDomainP        : String := nsRdfs ++ "domain"
def rdfsRangeP         : String := nsRdfs ++ "range"

/-- Property-characteristic classes whose members are object properties
    in the OWL 2 RDF mapping. -/
def objCharacteristics : List String :=
  [nsOwl ++ "SymmetricProperty", nsOwl ++ "TransitiveProperty",
   nsOwl ++ "InverseFunctionalProperty", nsOwl ++ "AsymmetricProperty",
   nsOwl ++ "ReflexiveProperty", nsOwl ++ "IrreflexiveProperty"]

def owlFunctionalPropC : String := nsOwl ++ "FunctionalProperty"

/-- The OWL 2 datatype map (Structural Specification §4) plus
    `rdfs:Literal`, `rdf:XMLLiteral`, `rdf:PlainLiteral` and
    `rdf:langString`. -/
def builtinDatatypes : List String :=
  [nsRdfs ++ "Literal",
   nsRdf ++ "XMLLiteral", nsRdf ++ "PlainLiteral", nsRdf ++ "langString",
   nsOwl ++ "real", nsOwl ++ "rational",
   nsXsd ++ "string", nsXsd ++ "boolean", nsXsd ++ "decimal",
   nsXsd ++ "integer", nsXsd ++ "double", nsXsd ++ "float",
   nsXsd ++ "date", nsXsd ++ "time", nsXsd ++ "dateTime",
   nsXsd ++ "dateTimeStamp", nsXsd ++ "gYear", nsXsd ++ "gMonth",
   nsXsd ++ "gDay", nsXsd ++ "gYearMonth", nsXsd ++ "gMonthDay",
   nsXsd ++ "duration", nsXsd ++ "yearMonthDuration",
   nsXsd ++ "dayTimeDuration",
   nsXsd ++ "byte", nsXsd ++ "short", nsXsd ++ "int", nsXsd ++ "long",
   nsXsd ++ "unsignedByte", nsXsd ++ "unsignedShort",
   nsXsd ++ "unsignedInt", nsXsd ++ "unsignedLong",
   nsXsd ++ "negativeInteger", nsXsd ++ "nonNegativeInteger",
   nsXsd ++ "nonPositiveInteger", nsXsd ++ "positiveInteger",
   nsXsd ++ "hexBinary", nsXsd ++ "base64Binary", nsXsd ++ "anyURI",
   nsXsd ++ "language", nsXsd ++ "normalizedString", nsXsd ++ "token",
   nsXsd ++ "NMTOKEN", nsXsd ++ "Name", nsXsd ++ "NCName"]

/-- Built-in annotation properties (Structural Specification §5.5). -/
def builtinAnnProps : List String :=
  [nsRdfs ++ "label", nsRdfs ++ "comment", nsRdfs ++ "seeAlso",
   nsRdfs ++ "isDefinedBy",
   nsOwl ++ "versionInfo", nsOwl ++ "deprecated",
   nsOwl ++ "backwardCompatibleWith", nsOwl ++ "incompatibleWith",
   nsOwl ++ "priorVersion"]

/-- Built-in top and bottom properties (§5.3, §5.4). -/
def builtinProps : List String :=
  [nsOwl ++ "topObjectProperty", nsOwl ++ "bottomObjectProperty",
   nsOwl ++ "topDataProperty", nsOwl ++ "bottomDataProperty"]

/-- `rdf:type` objects that DECLARE an entity rather than assert class
    membership. -/
def declarationTypes : List String :=
  [nsOwl ++ "Class", nsOwl ++ "ObjectProperty", nsOwl ++ "DatatypeProperty",
   nsOwl ++ "AnnotationProperty", nsRdfs ++ "Datatype",
   nsOwl ++ "NamedIndividual", nsOwl ++ "Ontology",
   nsOwl ++ "DeprecatedClass", nsOwl ++ "DeprecatedProperty",
   nsOwl ++ "OntologyProperty", nsOwl ++ "DataRange"]

/-- Reserved IRIs a DL document may carry as an `rdf:type` object.

    The legacy typings `rdfs:Class`, `rdf:Property` and `rdf:List` are
    NOT here. OWL 2 Mapping to RDF Graphs §3.1.2, Table 5, removes each
    of them only when it is redundant (the node also carries the OWL 2
    typing, or the list structure); a copy that is not redundant is a
    triple no pattern of §3.2 consumes, and §3.2.5 ends "the graph G
    MUST be empty". Until 2026-10-10 the three were whitelisted
    unconditionally, which accepted `WebOnt-imports-004` (an imported
    `rdfs:Class` with no `owl:Class` declaration; annotated FULL). -/
def typeObjectWhitelist : List String :=
  declarationTypes ++ objCharacteristics ++ builtinDatatypes ++
  [owlFunctionalPropC, nsOwl ++ "Restriction",
   nsOwl ++ "Thing", nsOwl ++ "Nothing",
   nsOwl ++ "AllDifferent", nsOwl ++ "AllDisjointClasses",
   nsOwl ++ "AllDisjointProperties", nsOwl ++ "Axiom",
   nsOwl ++ "Annotation", nsOwl ++ "NegativePropertyAssertion"]

/-- Reserved IRIs acceptable as a triple SUBJECT: the built-in entities
    OWL 2 DL lets an ontology talk about. -/
def subjectWhitelist : List String :=
  [nsOwl ++ "Thing", nsOwl ++ "Nothing"] ++ builtinDatatypes ++ builtinProps

/-- `rdf:type` objects acceptable in a HEADER-LESS typing-only
    document. Narrower than `typeObjectWhitelist` on purpose: a
    header-less document typing entities with `owl:Nothing` or
    `rdfs:Class` is species-FULL throughout the corpus. -/
def headerlessTypeWhitelist : List String :=
  declarationTypes ++ [nsOwl ++ "Thing"]

def cardinalityPreds : List String :=
  [nsOwl ++ "cardinality", nsOwl ++ "minCardinality",
   nsOwl ++ "maxCardinality", nsOwl ++ "qualifiedCardinality",
   nsOwl ++ "minQualifiedCardinality", nsOwl ++ "maxQualifiedCardinality"]

/-! ## Graph accessors, over entity keys -/

def subjKey : Subject → String
  | .iri i => "I" ++ i.val
  | .bnode b => "B" ++ b

/-- `none` for a literal or a triple term: neither is a class or
    property key. -/
def termKeyDl : Term → Option String
  | .iri i => some ("I" ++ i.val)
  | .bnode b => some ("B" ++ b)
  | .literal _ => none
  | .tripleTerm _ _ _ => none

def termIsIri (o : Term) (i : String) : Bool :=
  match o with
  | .iri x => x.val == i
  | _ => false

def subjectsTyped (g : Graph) (ty : String) : List String :=
  g.filterMap (fun t =>
    if t.p.val == rdfTypeP && termIsIri t.o ty then some (subjKey t.s) else none)

def subjectsOfP (g : Graph) (p : String) : List String :=
  g.filterMap (fun t => if t.p.val == p then some (subjKey t.s) else none)

def objectKeysOf (g : Graph) (p : String) : List String :=
  g.filterMap (fun t => if t.p.val == p then termKeyDl t.o else none)

def hasTripleSp (g : Graph) (sk p : String) : Bool :=
  g.any (fun t => t.p.val == p && subjKey t.s == sk)

def findObjectSp (g : Graph) (sk p : String) : Option Term :=
  (g.find? (fun t => t.p.val == p && subjKey t.s == sk)).map (·.o)

def countSp (g : Graph) (sk p : String) : Nat :=
  (g.filter (fun t => t.p.val == p && subjKey t.s == sk)).length

def dedupStrs : List String → List String
  | [] => []
  | x :: rest => if rest.contains x then dedupStrs rest else x :: dedupStrs rest

/-- Members of an RDF collection, fuel-bounded by the graph size: each
    step consumes one `rdf:rest` link. -/
def collectionMembers (g : Graph) : Term → Nat → List Term
  | _, 0 => []
  | node, f + 1 =>
      match termKeyDl node with
      | none => []
      | some nk =>
          if termIsIri node rdfNilI then []
          else match findObjectSp g nk rdfFirstP with
               | none => []
               | some first =>
                   match findObjectSp g nk rdfRestP with
                   | none => [first]
                   | some rest => first :: collectionMembers g rest f

/-! ## The declaration index -/

structure DeclIndex where
  cls      : List String   -- typed owl:Class / owl:DeprecatedClass
  restr    : List String   -- typed owl:Restriction
  datatype : List String   -- typed rdfs:Datatype / owl:DataRange
  objProp  : List String
  dataProp : List String
  annProp  : List String   -- typed owl:AnnotationProperty / owl:OntologyProperty
  charProp : List String   -- an object characteristic or owl:FunctionalProperty
  hasDR    : List String   -- carries rdfs:domain or rdfs:range
  inv      : List String   -- takes part in owl:inverseOf, either side
  annSubj  : List String   -- typed owl:Ontology / owl:Axiom / owl:Annotation

def subjectsTypedAny (g : Graph) (tys : List String) : List String :=
  tys.flatMap (subjectsTyped g)

def buildDeclIndex (g : Graph) : DeclIndex :=
  { cls      := subjectsTypedAny g [owlClassC, nsOwl ++ "DeprecatedClass"]
  , restr    := subjectsTyped g owlRestrictionC
  , datatype := subjectsTypedAny g [rdfsDatatypeC, owlDataRangeC]
  , objProp  := subjectsTyped g owlObjPropC
  , dataProp := subjectsTyped g owlDataPropC
  , annProp  := subjectsTypedAny g [owlAnnPropC, owlOntPropC]
  , charProp := subjectsTypedAny g (owlFunctionalPropC :: objCharacteristics)
  , hasDR    := subjectsOfP g rdfsDomainP ++ subjectsOfP g rdfsRangeP
  , inv      := subjectsOfP g owlInverseOfP ++ objectKeysOf g owlInverseOfP
  , annSubj  := subjectsTypedAny g
                  [owlOntologyC, nsOwl ++ "Axiom", nsOwl ++ "Annotation"] }

/-- Acceptable wherever the RDF mapping demands a property: a declared
    object, data or annotation property; a built-in; a
    property-characteristic typing disambiguated by
    `rdfs:domain`/`rdfs:range`; or participation in `owl:inverseOf`. -/
def propEvidence (d : DeclIndex) (k : String) : Bool :=
  d.objProp.contains k || d.dataProp.contains k || d.annProp.contains k ||
  d.inv.contains k ||
  (d.charProp.contains k && (d.hasDR.contains k || d.inv.contains k))

/-- Defined as a class expression: a declared class, datatype or
    restriction, or a node carrying class-expression structure. -/
def classEvidence (g : Graph) (d : DeclIndex) (k : String) : Bool :=
  d.cls.contains k || d.datatype.contains k || d.restr.contains k ||
  hasTripleSp g k owlIntersectionOfP || hasTripleSp g k owlUnionOfP ||
  hasTripleSp g k owlComplementOfP || hasTripleSp g k owlOneOfP ||
  hasTripleSp g k owlOnPropertyP

/-- Usable in a DL data-range position: built-in, declared as a class
    (the legacy corpus shape), or carrying a datatype definition. -/
def datatypeEvidence (g : Graph) (d : DeclIndex) (dt : String) : Bool :=
  builtinDatatypes.contains dt ||
  d.cls.contains ("I" ++ dt) ||
  hasTripleSp g ("I" ++ dt) owlEquivClassP ||
  hasTripleSp g ("I" ++ dt) owlOnDatatypeP ||
  hasTripleSp g ("I" ++ dt) owlOneOfP

/-! ## Header discipline, per DOCUMENT and before imports merge -/

/-- Acceptable in a header-less document: only entity typings whose
    subject is a blank node or a non-reserved IRI, and whose object is
    a declaration class, `owl:Thing`, a blank node, or a non-reserved
    IRI. -/
def typingOnlyTriple (t : Triple) : Bool :=
  t.p.val == rdfTypeP &&
  (match t.s with
   | .bnode _ => true
   | .iri i => !(iriReserved i.val)) &&
  (match t.o with
   | .bnode _ => true
   | .literal _ => false
   | .tripleTerm _ _ _ => false
   | .iri o => headerlessTypeWhitelist.contains o.val || !(iriReserved o.val))

/-- No `owl:Ontology` header (unless the document is typing-only), or
    more than one header that is not the object of `owl:imports` or
    `owl:priorVersion` — no unique root ontology node. -/
def docHeaderViolations (g : Graph) : List String :=
  let headers := dedupStrs (subjectsTyped g owlOntologyC)
  let nonroot := objectKeysOf g owlImportsP ++ objectKeysOf g owlPriorVersionP
  let roots := headers.filter (fun h => !(nonroot.contains h))
  match headers with
  | [] => if g.all typingOnlyTriple then [] else ["no-ontology-header"]
  | _ => if roots.length > 1 then ["multiple-root-ontology-headers"] else []

/-! ## Body checks, on the merged graph -/

/-- Every element but the last: the strict interior for the role-chain
    regularity check. -/
def dropLastTerm : List Term → List Term
  | [] => []
  | [_] => []
  | x :: rest => x :: dropLastTerm rest

/-- OWL 2 Structural Specification §11.2, Restriction on the Property
Hierarchy. The first alternative exempts a chain targeting the named
top object property, even if it occurs inside the chain. This diagnostic
compares RDF node keys. The hierarchy check also examines inverses. -/
def interiorSelfViolations (self : String) (members : List Term) : List String :=
  if self != "I" ++ owlTopObjectP &&
      (dropLastTerm members.tail).any (fun m => termKeyDl m == some self)
  then ["property-inside-own-chain: " ++ self] else []

theorem interiorSelfViolations_iff (self : String) (members : List Term) :
    interiorSelfViolations self members ≠ [] ↔
      self ≠ "I" ++ owlTopObjectP ∧ ∃ m ∈ members.tail.dropLast, termKeyDl m = some self := by
  have drop (xs : List Term) : dropLastTerm xs = xs.dropLast := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases xs with
      | nil => rfl
      | cons _ _ => exact congrArg (x :: ·) ih
  simp [interiorSelfViolations, drop]

/-- Does `sk` carry the typing `sk rdf:type ty`? -/
def hasTypeSp (g : Graph) (sk ty : String) : Bool :=
  g.any (fun t => t.p.val == rdfTypeP && subjKey t.s == sk && termIsIri t.o ty)

def rdfsClassC    : String := nsRdfs ++ "Class"
def rdfPropertyC  : String := nsRdf ++ "Property"
def rdfListC      : String := nsRdf ++ "List"

/-- The property typings whose presence makes `x rdf:type rdf:Property`
    redundant (Table 5, rows 7 to 13). -/
def propertyTypings : List String :=
  [owlObjPropC, owlFunctionalPropC, nsOwl ++ "InverseFunctionalProperty",
   nsOwl ++ "TransitiveProperty", owlDataPropC, owlAnnPropC, owlOntPropC]

/-- OWL 2 Mapping to RDF Graphs §3.1.2, Table 5: "Triples to be Removed
    for Backwards Compatibility with OWL 1 DL". A triple of the right-
    hand column is removed from G when the pattern of the left-hand
    column is present:

    * `x rdf:type rdfs:Class` when `x` is also typed `owl:Class`,
      `rdfs:Datatype`, `owl:DataRange` or `owl:Restriction`;
    * `x rdf:type owl:Class` when `x` is also typed `owl:Restriction`;
    * `x rdf:type rdf:Property` when `x` is also typed with an OWL
      property class;
    * `x rdf:type rdf:List` when `x` has `rdf:first` and `rdf:rest`.

    (The first row, `x rdf:type owl:Ontology`, is the header discipline
    and is handled by `docHeaderViolations`.) -/
def table5Redundant (g : Graph) (t : Triple) : Bool :=
  if t.p.val != rdfTypeP then false
  else match t.o with
  | .iri o =>
      let sk := subjKey t.s
      if o.val == rdfsClassC then
        hasTypeSp g sk owlClassC || hasTypeSp g sk rdfsDatatypeC ||
        hasTypeSp g sk owlDataRangeC || hasTypeSp g sk owlRestrictionC
      else if o.val == owlClassC then hasTypeSp g sk owlRestrictionC
      else if o.val == rdfPropertyC then propertyTypings.any (hasTypeSp g sk)
      else if o.val == rdfListC then
        hasTripleSp g sk rdfFirstP && hasTripleSp g sk rdfRestP
      else false
  | _ => false

/-- G after Table 5. -/
def dropTable5Redundant (g : Graph) : Graph :=
  g.filter (fun t => !table5Redundant g t)

/-- The keys of the ROOT ontology headers of a graph: typed
    `owl:Ontology` and not the object of an `owl:imports` or
    `owl:priorVersion` link from a different node. -/
def rootHeaderKeys (g : Graph) : List String :=
  let headers := dedupStrs (subjectsTyped g owlOntologyC)
  -- A header that imports itself is still a root: only a link from a
  -- DIFFERENT header makes a node a non-root.
  let nonroot := g.filterMap (fun t =>
    if (t.p.val == owlImportsP || t.p.val == owlPriorVersionP) &&
       termKeyDl t.o != some (subjKey t.s) then termKeyDl t.o else none)
  headers.filter (fun h => !(nonroot.contains h))

/-- The keys of the ROOT ontology headers of one document: typed
    `owl:Ontology` and not the object of an `owl:imports` or
    `owl:priorVersion` link from another node (the nested `<owl:Ontology rdf:about=...>` objects
    of OWL 1 style documents are not roots), plus the `owl:versionIRI`
    objects of those roots (`rootHeaderKeys` gives the roots alone). -/
def rootOntologyKeys (g : Graph) : List String :=
  let roots := rootHeaderKeys g
  roots ++ (g.filterMap (fun t =>
    if t.p.val == nsOwl ++ "versionIRI" && roots.contains (subjKey t.s)
    then termKeyDl t.o else none))

/-- Canonical parsing step CP 2.1 (Structural Specification §3.6): "Retrieve
    the ontology document DI from I". All steps of the process MUST be
    completed, so an `owl:imports` target that cannot be retrieved makes
    the document unparseable and therefore not an OWL 2 DL ontology
    document (OWL 2 Conformance §2.1.1).

    `available` holds the IRIs the caller can retrieve; `none` means the
    caller cannot say, and no retrieval failure is asserted. A document
    is also retrievable at its own ontology IRI and version IRI
    (Structural Specification §3.2: "If O contains an ontology IRI OI but
    no version IRI, then the ontology document of O SHOULD be accessible
    via the IRI OI"), so `own` holds the root header keys of the
    documents the check reads. -/
def unresolvedImportViolations (available : Option (List String)) (own : List String)
    (g : Graph) : List String :=
  match available with
  | none => []
  | some av =>
      (dedupStrs (objectKeysOf g owlImportsP)).filterMap (fun k =>
        if k.startsWith "I" && !(av.contains (k.drop 1).toString) && !(own.contains k)
        then some ("unresolved-import: " ++ (k.drop 1).toString) else none)

def tripleViolations (g : Graph) (d : DeclIndex) (t : Triple) : List String :=
  let v1 :=                                   -- reserved-vocabulary subject
    match t.s with
    | .iri i =>
        if iriReserved i.val && !(subjectWhitelist.contains i.val)
        then ["reserved-vocabulary-subject: " ++ i.val] else []
    | _ => []
  let v2 :=                                   -- undeclared assertion predicate
    if iriReserved t.p.val then []
    else if builtinAnnProps.contains t.p.val || builtinProps.contains t.p.val then []
    else if propEvidence d ("I" ++ t.p.val) then []
    else if d.annSubj.contains (subjKey t.s) then []
    else ["untyped-predicate: " ++ t.p.val]
  let v3 :=                                   -- rdf:type object discipline
    if t.p.val != rdfTypeP then []
    else match t.o with
    | .literal _ => ["literal-as-type-object"]
    | .tripleTerm _ _ _ => ["triple-term-as-type-object"]
    | .bnode b =>
        if classEvidence g d ("B" ++ b) then [] else ["undefined-bnode-class-expression"]
    | .iri o =>
        if iriReserved o.val then
          (if typeObjectWhitelist.contains o.val then []
           else ["reserved-vocabulary-as-class: " ++ o.val])
        else if classEvidence g d ("I" ++ o.val) then []
        else ["untyped-class: " ++ o.val]
  let v4 :=                                   -- owl:onProperty filler
    if t.p.val != owlOnPropertyP then []
    else match t.o with
    | .literal _ => ["literal-as-onProperty"]
    | .tripleTerm _ _ _ => ["triple-term-as-onProperty"]
    | .bnode b => if d.inv.contains ("B" ++ b) then [] else ["undefined-bnode-onProperty"]
    | .iri o =>
        if builtinProps.contains o.val then []
        else if iriReserved o.val then ["reserved-vocabulary-as-onProperty: " ++ o.val]
        else if propEvidence d ("I" ++ o.val) then []
        else ["untyped-onProperty: " ++ o.val]
  let v5 :=                                   -- object property, literal object
    match t.o with
    | .literal _ =>
        if d.objProp.contains ("I" ++ t.p.val)
        then ["object-property-with-literal-object: " ++ t.p.val] else []
    | _ => []
  let v6 :=                                   -- literal datatype usable in DL
    match t.o with
    | .literal l =>
        let dt := l.val.datatype.val
        if datatypeEvidence g d dt then []
        else if iriReserved dt then ["reserved-vocabulary-as-datatype: " ++ dt]
        else ["undefined-datatype: " ++ dt]
    | _ => []
  let v7 :=                                   -- range / onDatatype fillers
    if (t.p.val == rdfsRangeP && d.dataProp.contains (subjKey t.s))
       || t.p.val == owlOnDatatypeP then
      match t.o with
      | .iri o =>
          if datatypeEvidence g d o.val then []
          else if iriReserved o.val then ["reserved-vocabulary-as-datatype: " ++ o.val]
          else ["undefined-datatype: " ++ o.val]
      | _ => []
    else []
  let v8 :=                                   -- rdf:List node discipline
    if t.p.val == rdfFirstP || t.p.val == rdfRestP then
      let sk := subjKey t.s
      if countSp g sk rdfFirstP == 1 && countSp g sk rdfRestP == 1 then []
      else ["malformed-rdf-list-node"]
    else []
  let v9 :=                                   -- property inside its own chain
    if t.p.val == owlChainP then
      interiorSelfViolations (subjKey t.s) (collectionMembers g t.o g.length)
    else []
  v1 ++ v2 ++ v3 ++ v4 ++ v5 ++ v6 ++ v7 ++ v8 ++ v9

/-- Illegal punning. Blank-node keys are skipped — a blank node typed
    both `owl:Class` and `owl:Restriction` is legitimate — which is what
    the `"I"` prefix test is for. -/
def punningViolationsKeys (d : DeclIndex) : List String → List String
  | [] => []
  | k :: rest =>
      let here :=
        if !(k.startsWith "I") then []
        else
          (if d.cls.contains k && d.datatype.contains k
           then ["illegal-punning-class-datatype: " ++ k] else []) ++
          (if d.objProp.contains k && d.dataProp.contains k
           then ["illegal-punning-object-data-property: " ++ k] else []) ++
          (if d.objProp.contains k && d.annProp.contains k
           then ["illegal-punning-object-annotation-property: " ++ k] else []) ++
          (if d.dataProp.contains k && d.annProp.contains k
           then ["illegal-punning-data-annotation-property: " ++ k] else [])
      here ++ punningViolationsKeys d rest

def punningViolations (d : DeclIndex) : List String :=
  punningViolationsKeys d (dedupStrs (d.cls ++ d.objProp ++ d.dataProp))

/-! ## Structural Specification §11: the global restrictions

Read off the RDF graph, over the axioms of the whole closure (the caller
passes the merged graph). The clauses, in the order of §11.2:

* the restriction on `owl:topDataProperty`;
* the restrictions on datatypes: a built-in datatype is not redefined, a
  datatype has at most one definition, and definitions are acyclic;
* the restriction on simple roles (§11.1 defines "simple");
* the restriction on the property hierarchy (regularity);
* the restrictions on anonymous individuals.

Object property expressions are `Ope`: a property key and whether it is
inverted. A node `_:x owl:inverseOf P` denotes `ObjectInverseOf( P )`
(Mapping to RDF Graphs Table 1); `P owl:inverseOf Q` with an IRI subject is
the axiom `InverseObjectProperties( P Q )`. -/

structure Ope where
  key : String
  inv : Bool
deriving DecidableEq

def Ope.flip (o : Ope) : Ope := { o with inv := !o.inv }

def owlSameAsP          : String := nsOwl ++ "sameAs"
def owlDifferentFromP   : String := nsOwl ++ "differentFrom"
def owlHasSelfP         : String := nsOwl ++ "hasSelf"
def owlHasValueP        : String := nsOwl ++ "hasValue"
def owlEquivPropP       : String := nsOwl ++ "equivalentProperty"
def owlPropDisjointP    : String := nsOwl ++ "propertyDisjointWith"
def owlMembersP         : String := nsOwl ++ "members"
def owlDistinctMembersP : String := nsOwl ++ "distinctMembers"
def owlSourceIndP       : String := nsOwl ++ "sourceIndividual"
def owlTargetIndP       : String := nsOwl ++ "targetIndividual"
def owlOnDatatypeP'     : String := nsOwl ++ "onDatatype"
def owlDtComplementP    : String := nsOwl ++ "datatypeComplementOf"
def rdfsSubPropertyOfP  : String := nsRdfs ++ "subPropertyOf"
def owlBottomObjectP    : String := nsOwl ++ "bottomObjectProperty"
def owlTopDataP         : String := nsOwl ++ "topDataProperty"
def owlAssertionPropP   : String := nsOwl ++ "assertionProperty"

/-- The expression a term denotes in object-property position. -/
def opeOfTerm (g : Graph) (t : Term) : Option Ope :=
  match t with
  | .iri i => some ⟨"I" ++ i.val, false⟩
  | .bnode b =>
      match findObjectSp g ("B" ++ b) owlInverseOfP with
      | some (.iri p) => some ⟨"I" ++ p.val, true⟩
      | _ => none
  | _ => none

def subjTermDl : Subject → Term
  | .iri i => .iri i
  | .bnode b => .bnode b

def opeOfSubject (g : Graph) (s : Subject) : Option Ope := opeOfTerm g (subjTermDl s)

/-- A characteristic can be asserted on an ObjectInverseOf expression.
Resolve its RDF subject before checking the underlying property key. -/
def typedOpes (g : Graph) (resolve : Subject → Option Ope) (ty : String) : List Ope :=
  g.filterMap fun t =>
    if t.p.val == rdfTypeP && termIsIri t.o ty then resolve t.s else none

theorem mem_typedOpes (g : Graph) (resolve : Subject → Option Ope) (ty : String) (o : Ope) :
    o ∈ typedOpes g resolve ty ↔
      ∃ t ∈ g, t.p.val = rdfTypeP ∧ termIsIri t.o ty = true ∧ resolve t.s = some o := by
  simp [typedOpes, List.mem_filterMap, and_assoc]

theorem inverse_mem_typedOpes {g : Graph} {t : Triple} {b ty : String} {p : WfIri}
    (ht : t ∈ g) (hs : t.s = .bnode b) (hp : t.p.val = rdfTypeP)
    (ho : termIsIri t.o ty = true) (hi : findObjectSp g ("B" ++ b) owlInverseOfP = some (.iri p)) :
    ⟨"I" ++ p.val, true⟩ ∈ typedOpes g (opeOfSubject g) ty := by
  apply (mem_typedOpes ..).mpr
  exact ⟨t, ht, hp, ho, by simp [hs, opeOfSubject, subjTermDl, opeOfTerm, hi]⟩

/-- The relation → of §11.1: sub-property, equivalence, inverse and
symmetry axioms, closed under taking inverses ("if OPE1 → OPE2 holds,
then INV(OPE1) → INV(OPE2) holds as well"). -/
def hierarchyEdges (g : Graph) : List (Ope × Ope) :=
  let direct : List (Ope × Ope) := g.flatMap (fun t =>
    if t.p.val == rdfsSubPropertyOfP then
      match opeOfSubject g t.s, opeOfTerm g t.o with
      | some a, some b => [(a, b)]
      | _, _ => []
    else if t.p.val == owlEquivPropP then
      match opeOfSubject g t.s, opeOfTerm g t.o with
      | some a, some b => [(a, b), (b, a)]
      | _, _ => []
    else if t.p.val == owlInverseOfP then
      match t.s, t.o with
      | .iri p, .iri q =>
          [(⟨"I" ++ p.val, false⟩, ⟨"I" ++ q.val, true⟩),
           (⟨"I" ++ q.val, true⟩, ⟨"I" ++ p.val, false⟩)]
      | _, _ => []
    else [])
  let symmetric := (typedOpes g (opeOfSubject g) (nsOwl ++ "SymmetricProperty")).map
    (fun o => (o, o.flip))
  let base := direct ++ symmetric
  base ++ base.map (fun (a, b) => (a.flip, b.flip))

/-- The forward closure of `start` under `edges`: every `OPE'` with
`start →* OPE'`. -/
def forwardClosure (edges : List (Ope × Ope)) (start : List Ope) : Nat → List Ope
  | 0 => start
  | f + 1 =>
      let added := (edges.filterMap (fun (a, b) =>
        if start.contains a && !(start.contains b) then some b else none)).eraseDups
      if added.isEmpty then start else forwardClosure edges (start ++ added) f

/-- Composite object property expressions (§11.1): the top and bottom
object properties, the targets of a chain axiom with n > 1, and the
transitive ones; each together with its inverse. -/
def compositeOpes (g : Graph) : List Ope :=
  let top : List Ope := [⟨"I" ++ owlTopObjectP, false⟩, ⟨"I" ++ owlBottomObjectP, false⟩]
  let trans := typedOpes g (opeOfSubject g) (nsOwl ++ "TransitiveProperty")
  let chains : List Ope := g.filterMap (fun t =>
    if t.p.val == owlChainP && (collectionMembers g t.o g.length).length ≥ 2
    then opeOfSubject g t.s else none)
  let seeds := top ++ trans ++ chains
  seeds ++ seeds.map Ope.flip

/-- The keys of the non-simple object properties: those reachable by →*
from a composite expression. -/
def nonsimpleKeys (g : Graph) : List String :=
  let edges := hierarchyEdges g
  let ns := forwardClosure edges (compositeOpes g) (edges.length + 1)
  (ns.map (·.key)).eraseDups

def simpleRoleCharacteristics : List String :=
  [owlFunctionalPropC, nsOwl ++ "InverseFunctionalProperty",
   nsOwl ++ "IrreflexiveProperty", nsOwl ++ "AsymmetricProperty"]

private def characteristicViolations (g : Graph) (resolve : Subject → Option Ope)
    (ns : List String) : List String :=
  simpleRoleCharacteristics.flatMap (fun ty =>
    (typedOpes g resolve ty).flatMap (fun o =>
      if ns.contains o.key then ["non-simple-property-in-characteristic: " ++ o.key] else []))

/-- Restriction on simple roles (§11.2): cardinality restrictions,
`ObjectHasSelf`, and the functional, inverse-functional, irreflexive,
asymmetric and disjointness axioms contain only simple object
properties. -/
def simpleRoleViolations (g : Graph) (ns : List String) : List String :=
  let keyOfTerm := fun (t : Term) => (opeOfTerm g t).map (·.key)
  let restrictions := (dedupStrs (subjectsOfP g owlOnPropertyP)).flatMap (fun r =>
    if cardinalityPreds.any (fun cp => hasTripleSp g r cp) || hasTripleSp g r owlHasSelfP then
      match (findObjectSp g r owlOnPropertyP).bind keyOfTerm with
      | some k => if ns.contains k then ["non-simple-property-in-restriction: " ++ k] else []
      | none => []
    else [])
  let characteristics := characteristicViolations g (opeOfSubject g) ns
  let disjoint := g.flatMap (fun t =>
    if t.p.val == owlPropDisjointP then
      [opeOfSubject g t.s, opeOfTerm g t.o].flatMap (fun o? =>
        match o? with
        | some o => if ns.contains o.key then ["non-simple-property-in-disjointness: " ++ o.key] else []
        | none => [])
    else [])
  let allDisjoint := (subjectsTyped g (nsOwl ++ "AllDisjointProperties")).flatMap (fun n =>
    match findObjectSp g n owlMembersP with
    | some l =>
        (collectionMembers g l g.length).flatMap (fun m =>
          match keyOfTerm m with
          | some k => if ns.contains k then ["non-simple-property-in-disjointness: " ++ k] else []
          | none => [])
    | none => [])
  restrictions ++ characteristics ++ disjoint ++ allDisjoint

private theorem mem_forwardClosure (edges : List (Ope × Ope)) (start : List Ope) (fuel : Nat)
    (o : Ope) (h : o ∈ start) : o ∈ forwardClosure edges start fuel := by
  induction fuel generalizing start with
  | zero => exact h
  | succ n ih =>
    rw [forwardClosure]
    dsimp
    split
    · exact h
    · apply ih
      exact List.mem_append_left _ h

/-- Both a named property and its inverse inherit the non-simplicity of a
transitive expression, regardless of which expression bears each typing. -/
theorem transitive_characteristic_rejected {g : Graph} {key ty : String} {invT invC : Bool}
    (trans : ⟨key, invT⟩ ∈ typedOpes g (opeOfSubject g) (nsOwl ++ "TransitiveProperty"))
    (kind : ty ∈ simpleRoleCharacteristics)
    (char : ⟨key, invC⟩ ∈ typedOpes g (opeOfSubject g) ty) :
    "non-simple-property-in-characteristic: " ++ key ∈ simpleRoleViolations g (nonsimpleKeys g) := by
  have seed : (⟨key, invT⟩ : Ope) ∈ compositeOpes g := by simp [compositeOpes, trans]
  have ns : key ∈ nonsimpleKeys g :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, mem_forwardClosure _ _ _ _ seed, rfl⟩)
  have hit : "non-simple-property-in-characteristic: " ++ key ∈
      characteristicViolations g (opeOfSubject g) (nonsimpleKeys g) := by
    apply List.mem_flatMap.mpr
    exact ⟨ty, kind, List.mem_flatMap.mpr ⟨_, char, by simp [ns]⟩⟩
  simp only [simpleRoleViolations, List.mem_append]
  exact .inl (.inl (.inr hit))

/-- The strict-order constraints `A < B` a chain axiom imposes (§11.2,
Restriction on the Property Hierarchy). The five forms: the target is the
top object property; `R o R ⊑ R`; every operand below the target; the
first operand is the target and the rest are below it; the last operand
is the target and the rest are below it. The order is on properties, with
a property and its inverse identified. -/
def chainConstraints (sup : Ope) (opes : List Ope) : List (String × String) :=
  if sup.key == "I" ++ owlTopObjectP then []
  else if opes == [sup, sup] then []
  else if opes.head? == some sup then (opes.drop 1).map (fun o => (o.key, sup.key))
  else if opes.getLast? == some sup then (opes.dropLast).map (fun o => (o.key, sup.key))
  else opes.map (fun o => (o.key, sup.key))

/-- Neither the RDF diagnostic nor the order constraint generator rejects
a chain on the basis of its operands when the target is owl:topObjectProperty. -/
theorem topObject_chain (members : List Term) (opes : List Ope) :
    interiorSelfViolations ("I" ++ owlTopObjectP) members = [] ∧
      chainConstraints ⟨"I" ++ owlTopObjectP, false⟩ opes = [] := by
  simp [interiorSelfViolations, chainConstraints]

def chainAxioms (g : Graph) : List (Ope × List Ope) :=
  g.filterMap (fun t =>
    if t.p.val == owlChainP then
      match opeOfSubject g t.s with
      | none => none
      | some sup =>
          let ms := collectionMembers g t.o g.length
          let opes := ms.filterMap (opeOfTerm g)
          if ms.length ≥ 2 && opes.length == ms.length then some (sup, opes) else none
    else none)

/-- Transitive closure of a list of pairs, fuel-bounded by the number of
rounds. -/
def closePairs (ps : List (String × String)) : Nat → List (String × String)
  | 0 => ps
  | f + 1 =>
      let new := ps.flatMap (fun (a, b) =>
        ps.filterMap (fun (c, d) => if b == c then some (a, d) else none))
      let ps' := (ps ++ new).eraseDups
      if ps'.length == ps.length then ps else closePairs ps' f

/-- A strict partial order satisfying the constraints exists exactly when
the transitive closure of the required pairs is irreflexive and contains no
pair `A < B` with `B →* A`. -/
def regularityViolations (g : Graph) : List String :=
  let required := ((chainAxioms g).flatMap (fun (sup, opes) => chainConstraints sup opes)).eraseDups
  if required.isEmpty then [] else
  let edges := hierarchyEdges g
  let closed := closePairs required (required.length + 1)
  closed.flatMap (fun (a, b) =>
    if a == b then ["irregular-property-hierarchy: " ++ a ++ " < " ++ a]
    else if (forwardClosure edges [⟨b, false⟩] (edges.length + 1)).any (fun o => o.key == a)
    then ["irregular-property-hierarchy: " ++ a ++ " < " ++ b] else [])

/-- Evidence for annotation syntax in the RDF approximation of §11.2.
An annotation subject alone is insufficient evidence for its predicate.
Exclude conflicting property typings and reserved syntax predicates. -/
def annotationIriProperty (d : DeclIndex) (p : String) : Bool :=
  let k := "I" ++ p
  (builtinAnnProps.contains p || (!iriReserved p && d.annProp.contains k)) &&
    !d.objProp.contains k && !d.dataProp.contains k &&
    !d.charProp.contains k && !d.inv.contains k

/-- Mapping to RDF Graphs §3.2. A reified axiom or nested annotation
repeats the source, predicate and target of an asserted triple. Require
all three fields and the original triple, which is checked separately.
The caller supplies a duplicate-free enumeration of the graph. -/
private def annotationMetadata (g : Graph) (t : Triple) : Bool :=
  let src := nsOwl ++ "annotatedSource"
  let prop := nsOwl ++ "annotatedProperty"
  let tgt := nsOwl ++ "annotatedTarget"
  let fields := [src, prop, tgt]
  let k := subjKey t.s
  match t.s with
  | .iri _ => false
  | .bnode _ =>
    fields.contains t.p.val &&
    (hasTypeSp g k (nsOwl ++ "Axiom") || hasTypeSp g k (nsOwl ++ "Annotation")) &&
    fields.all (fun p => countSp g k p == 1) &&
    match (findObjectSp g k src).bind Term.toSubject?, findObjectSp g k prop, findObjectSp g k tgt with
    | some s, some (.iri p), some o => !fields.contains p.val && g.contains ⟨s, p, o⟩
    | _, _, _ => false

/-- Structural Specification §11.2 permits the data property only as a
superproperty. Annotation assertions and annotation property domain/range
axioms can mention the same IRI without using the data property (§10).
This RDF diagnostic approximates the axiom positions. It does not perform
the full reverse mapping or establish that a subproperty has data type. -/
def topDataMisused (g : Graph) (d : DeclIndex) (t : Triple) : Bool :=
  let isTopS := termIsIri t.s.toTerm owlTopDataP
  let isTopO := termIsIri t.o owlTopDataP
  t.p.val == owlTopDataP ||
    ((isTopS || isTopO) && !annotationIriProperty d t.p.val &&
      !(isTopO && !isTopS &&
        (t.p.val == rdfsSubPropertyOfP ||
          ((t.p.val == rdfsDomainP || t.p.val == rdfsRangeP) &&
            match t.s with
            | .iri p => annotationIriProperty d p.val
            | .bnode _ => false) ||
          annotationMetadata g t)))

private def topDataIssues (g : Graph) (d : DeclIndex) : List String :=
  g.filterMap (fun t =>
    if topDataMisused g d t then some "top-data-property-misused" else none)

def topDataViolations (g : Graph) : List String :=
  topDataIssues g (buildDeclIndex g)

/-- Metadata cannot hide an assertion using the top data property. -/
theorem topDataPredicate_rejected {g : Graph} {t : Triple} (ht : t ∈ g)
    (hp : t.p.val = owlTopDataP) :
    "top-data-property-misused" ∈ topDataViolations g := by
  apply List.mem_filterMap.mpr
  exact ⟨t, ht, by simp [topDataMisused, hp]⟩

theorem topData_annotation (g : Graph) (d : DeclIndex) (t : Triple)
    (hp : t.p.val ≠ owlTopDataP) (ha : annotationIriProperty d t.p.val = true) :
    topDataMisused g d t = false := by
  simp [topDataMisused, hp, ha]

theorem annotationIriProperty_no_punning (d : DeclIndex) (p : String)
    (ha : annotationIriProperty d p = true) :
    "I" ++ p ∉ d.objProp ∧ "I" ++ p ∉ d.dataProp := by
  simp [annotationIriProperty] at ha
  exact ⟨ha.1.1.1.2, ha.1.1.2⟩

/-- The datatypes occurring in a data range term. -/
def drDatatypes (g : Graph) : Nat → Term → List String
  | 0, _ => []
  | _ + 1, .iri i => [i.val]
  | f + 1, .bnode b =>
      let k := "B" ++ b
      (match findObjectSp g k owlOnDatatypeP' with
       | some t => drDatatypes g f t | none => []) ++
      (match findObjectSp g k owlDtComplementP with
       | some t => drDatatypes g f t | none => []) ++
      [owlIntersectionOfP, owlUnionOfP].flatMap (fun p =>
        match findObjectSp g k p with
        | some l => (collectionMembers g l g.length).flatMap (drDatatypes g f)
        | none => [])
  | _, _ => []

/-- An explicit declaration is a datatype occurrence. A custom
datatype requires a definition in the whole axiom closure (§11.2).
Use Table 5 for the exception, independently of the larger set of
RDF literal datatypes recognised by this reader. -/
def missingDefinition (defined : List String) (name : WfIri) : Bool :=
  !decide (Struct.DL.Builtin .datatype name) && !defined.contains name.val

theorem missingDefinition_iff (defined : List String) (name : WfIri) :
    missingDefinition defined name = true ↔
      ¬ Struct.DL.Builtin .datatype name ∧ name.val ∉ defined := by
  simp [missingDefinition]

private def missingDefinitions (g : Graph) (defined : List String) : List String :=
  g.filterMap fun t =>
    match t.s with
    | .iri i =>
      if t.p.val == rdfTypeP && termIsIri t.o rdfsDatatypeC && missingDefinition defined i
      then some ("datatype-without-definition: " ++ i.val) else none
    | .bnode _ => none

/-- Restrictions on datatypes (§11.2): no built-in datatype is redefined,
a datatype has at most one `DatatypeDefinition`, and the definitions are
acyclic. -/
def datatypeDefinitionViolations (g : Graph) (d : DeclIndex) : List String :=
  -- the object of a datatype definition is a data range
  let isDataRange := fun (t : Term) =>
    match t with
    | .bnode b => d.datatype.contains ("B" ++ b)
    | .iri i => d.datatype.contains ("I" ++ i.val) || builtinDatatypes.contains i.val
    | _ => false
  let defs : List (String × Term) := g.filterMap (fun t =>
    if t.p.val == owlEquivClassP then
      match t.s with
      | .iri i =>
          if d.datatype.contains ("I" ++ i.val) ||
             (builtinDatatypes.contains i.val && isDataRange t.o)
          then some (i.val, t.o) else none
      | _ => none
    else none)
  let names := defs.map (·.1)
  let uses : List (String × List String) :=
    defs.map (fun (n, o) => (n, drDatatypes g (g.length + 2) o))
  let reach := fun (n : String) =>
    let step := uses.filterMap (fun (m, us) => if m == n then some us else none) |>.flatten
    -- forward closure over the definition graph
    let rec go (seen : List String) (fuel : Nat) : List String :=
      match fuel with
      | 0 => seen
      | f + 1 =>
          let more := (seen.flatMap (fun x =>
            uses.filterMap (fun (m, us) => if m == x then some us else none) |>.flatten)).eraseDups
            |>.filter (fun x => !(seen.contains x))
          if more.isEmpty then seen else go (seen ++ more) f
    go step.eraseDups (uses.length + 2)
  missingDefinitions g names ++
  (names.eraseDups.flatMap (fun n =>
    (if builtinDatatypes.contains n then ["builtin-datatype-redefined: " ++ n] else []) ++
    (if (names.filter (· == n)).length > 1 then ["datatype-defined-twice: " ++ n] else []) ++
    (if (reach n).contains n then ["cyclic-datatype-definition: " ++ n] else [])))

def isBnodeTerm : Term → Bool
  | .bnode _ => true
  | _ => false

def isBnodeSubject : Subject → Bool
  | .bnode _ => true
  | _ => false

/-- Components of an undirected graph by incremental merging; `none` when an
edge joins two vertices already connected (a cycle, a parallel edge or a
loop). -/
def addEdge (comps : List (List String)) (a b : String) : Option (List (List String)) :=
  let ca := comps.find? (fun c => c.contains a)
  let cb := comps.find? (fun c => c.contains b)
  match ca, cb with
  | some x, some y =>
      if x == y then none
      else some ((x ++ y) :: comps.filter (fun c => c != x && c != y))
  | some x, none => some ((b :: x) :: comps.filter (fun c => c != x))
  | none, some y => some ((a :: y) :: comps.filter (fun c => c != y))
  | none, none => some ([a, b] :: comps)

def componentsOf (edges : List (String × String)) : Option (List (List String)) :=
  edges.foldlM (fun comps (a, b) => addEdge comps a b) []

/-! ### `componentsOf` without the scans for new vertices (https://github.com/danbri/factoidal/issues/812)

`addEdge` looks for the component of each end with `List.find?` over all
components, so n vertex-disjoint edges (a pair of blank nodes each) cost n²
(8,000 pairs 1.09 s, 32,000 pairs 14.79 s, issue 812). `componentsOfLoop`
carries the set of vertices already in a component: when neither end of an
edge is in it, no component contains them (`find?_none_of_not_covered`), so
the edge is a new two-vertex component without a scan (`addEdgeSeen_eq`).
`addEdge_covered` states which vertices a step covers; `componentsOf_eq_fast`
(`csimp`) runs the loop wherever `componentsOf` is called, with the same
components in the same order, so the forest verdict and the number of trees
without a leaf are those of `componentsOf`. An edge that touches a vertex
already in a component, with the other end new, and the first vertex of the
first component (one step along a chain, built in either direction) skips the
scan and the `filter` too: the components are pairwise disjoint
(`addEdge_disj`), so the first component is the only one equal to itself
(`addEdge_head_left`, `addEdge_head_right`). Any other edge that touches a
covered vertex still scans the component list. -/

/-- A vertex is in some component. -/
def Covered (comps : List (List String)) (v : String) : Prop := ∃ c ∈ comps, v ∈ c

theorem find?_none_of_not_covered {comps : List (List String)} {a : String}
    (h : ¬ Covered comps a) : comps.find? (fun c => c.contains a) = none := by
  rw [List.find?_eq_none]
  intro c hc hca
  exact h ⟨c, hc, by simpa using hca⟩

theorem covered_of_find? {comps : List (List String)} {a : String} {x : List String}
    (h : comps.find? (fun c => c.contains a) = some x) : x ∈ comps ∧ a ∈ x := by
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  exact ⟨h2, by simpa using h1⟩

/-- After an edge, the covered vertices are the old ones and the edge's ends. -/
theorem addEdge_covered {comps comps' : List (List String)} {a b : String}
    (h : addEdge comps a b = some comps') (v : String) :
    Covered comps' v ↔ (Covered comps v ∨ v = a ∨ v = b) := by
  unfold addEdge at h
  simp only at h
  split at h
  · rename_i x y hx hy
    obtain ⟨hxm, hax⟩ := covered_of_find? hx
    obtain ⟨hym, hby⟩ := covered_of_find? hy
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      constructor
      · rintro ⟨c, hc, hvc⟩
        simp only [List.mem_cons, List.mem_filter] at hc
        rcases hc with rfl | ⟨hc, _⟩
        · rcases List.mem_append.mp hvc with h1 | h1
          · exact Or.inl ⟨_, hxm, h1⟩
          · exact Or.inl ⟨_, hym, h1⟩
        · exact Or.inl ⟨c, hc, hvc⟩
      · rintro (⟨c, hc, hvc⟩ | rfl | rfl)
        · by_cases hcx : c = x
          · subst hcx; exact ⟨_, List.mem_cons_self .., List.mem_append_left _ hvc⟩
          · by_cases hcy : c = y
            · subst hcy; exact ⟨_, List.mem_cons_self .., List.mem_append_right _ hvc⟩
            · exact ⟨c, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc, by simp [hcx, hcy]⟩), hvc⟩
        · exact ⟨_, List.mem_cons_self .., List.mem_append_left _ hax⟩
        · exact ⟨_, List.mem_cons_self .., List.mem_append_right _ hby⟩
  · rename_i x hx hy
    obtain ⟨hxm, hax⟩ := covered_of_find? hx
    simp only [Option.some.injEq] at h
    subst h
    constructor
    · rintro ⟨c, hc, hvc⟩
      simp only [List.mem_cons, List.mem_filter] at hc
      rcases hc with rfl | ⟨hc, _⟩
      · rcases List.mem_cons.mp hvc with h1 | h1
        · exact Or.inr (Or.inr h1)
        · exact Or.inl ⟨_, hxm, h1⟩
      · exact Or.inl ⟨c, hc, hvc⟩
    · rintro (⟨c, hc, hvc⟩ | rfl | rfl)
      · by_cases hcx : c = x
        · subst hcx; exact ⟨_, List.mem_cons_self .., List.mem_cons_of_mem _ hvc⟩
        · exact ⟨c, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc, by simp [hcx]⟩), hvc⟩
      · exact ⟨_, List.mem_cons_self .., List.mem_cons_of_mem _ hax⟩
      · exact ⟨_, List.mem_cons_self .., List.mem_cons_self ..⟩
  · rename_i y hx hy
    obtain ⟨hym, hby⟩ := covered_of_find? hy
    simp only [Option.some.injEq] at h
    subst h
    constructor
    · rintro ⟨c, hc, hvc⟩
      simp only [List.mem_cons, List.mem_filter] at hc
      rcases hc with rfl | ⟨hc, _⟩
      · rcases List.mem_cons.mp hvc with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inl ⟨_, hym, h1⟩
      · exact Or.inl ⟨c, hc, hvc⟩
    · rintro (⟨c, hc, hvc⟩ | rfl | rfl)
      · by_cases hcy : c = y
        · subst hcy; exact ⟨_, List.mem_cons_self .., List.mem_cons_of_mem _ hvc⟩
        · exact ⟨c, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc, by simp [hcy]⟩), hvc⟩
      · exact ⟨_, List.mem_cons_self .., List.mem_cons_self ..⟩
      · exact ⟨_, List.mem_cons_self .., List.mem_cons_of_mem _ hby⟩
  · rename_i hx hy
    simp only [Option.some.injEq] at h
    subst h
    constructor
    · rintro ⟨c, hc, hvc⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · simp at hvc; rcases hvc with h1 | h1 <;> simp [h1]
      · exact Or.inl ⟨c, hc, hvc⟩
    · rintro (⟨c, hc, hvc⟩ | rfl | rfl)
      · exact ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
      · exact ⟨_, List.mem_cons_self .., by simp⟩
      · exact ⟨_, List.mem_cons_self .., by simp⟩


/-- Two components share no vertex. -/
def DisjL (c d : List String) : Prop := ∀ v, v ∈ c → v ∉ d

/-- The components are pairwise disjoint. -/
def Disj (comps : List (List String)) : Prop := comps.Pairwise DisjL

theorem DisjL.symm {c d : List String} (h : DisjL c d) : DisjL d c :=
  fun v hd hc => h v hc hd

theorem pairwise_ne {l : List (List String)} (h : l.Pairwise DisjL) :
    ∀ c ∈ l, ∀ d ∈ l, c ≠ d → DisjL c d := by
  induction l with
  | nil => intro c hc; simp at hc
  | cons x rest ih =>
    rw [List.pairwise_cons] at h
    intro c hc d hd hne
    rcases List.mem_cons.mp hc with hc1 | hc1 <;> rcases List.mem_cons.mp hd with hd1 | hd1
    · exact absurd (hc1.trans hd1.symm) hne
    · rw [hc1]; exact h.1 d hd1
    · rw [hd1]; exact (h.1 c hc1).symm
    · exact ih h.2 c hc1 d hd1 hne

theorem not_mem_of_find?_none {comps : List (List String)} {a : String}
    (h : comps.find? (fun c => c.contains a) = none) : ∀ c ∈ comps, a ∉ c := by
  intro c hc hac
  rw [List.find?_eq_none] at h
  exact h c hc (by simpa using hac)

theorem addEdge_disj {comps comps' : List (List String)} {a b : String}
    (hd : Disj comps) (h : addEdge comps a b = some comps') : Disj comps' := by
  unfold addEdge at h
  simp only at h
  unfold Disj at *
  split at h
  · rename_i x y hx hy
    obtain ⟨hxm, hax⟩ := covered_of_find? hx
    obtain ⟨hym, hby⟩ := covered_of_find? hy
    split at h
    · simp at h
    · rename_i hxy
      have hxy' : x ≠ y := fun e => hxy (by simp [e])
      simp only [Option.some.injEq] at h
      subst h
      rw [List.pairwise_cons]
      refine ⟨?_, hd.filter _⟩
      intro c hc v hv hvc
      simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      rcases List.mem_append.mp hv with hv | hv
      · exact pairwise_ne hd x hxm c hc.1 (fun e => hc.2.1 e.symm) v hv hvc
      · exact pairwise_ne hd y hym c hc.1 (fun e => hc.2.2 e.symm) v hv hvc
  · rename_i x hx hy
    obtain ⟨hxm, hax⟩ := covered_of_find? hx
    have hb := not_mem_of_find?_none hy
    simp only [Option.some.injEq] at h
    subst h
    rw [List.pairwise_cons]
    refine ⟨?_, hd.filter _⟩
    intro c hc v hv hvc
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hc
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hb c hc.1 hvc
    · exact pairwise_ne hd x hxm c hc.1 (fun e => hc.2 e.symm) v hv hvc
  · rename_i y hx hy
    obtain ⟨hym, hby⟩ := covered_of_find? hy
    have ha := not_mem_of_find?_none hx
    simp only [Option.some.injEq] at h
    subst h
    rw [List.pairwise_cons]
    refine ⟨?_, hd.filter _⟩
    intro c hc v hv hvc
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hc
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha c hc.1 hvc
    · exact pairwise_ne hd y hym c hc.1 (fun e => hc.2 e.symm) v hv hvc
  · rename_i hx hy
    have ha := not_mem_of_find?_none hx
    have hb := not_mem_of_find?_none hy
    simp only [Option.some.injEq] at h
    subst h
    rw [List.pairwise_cons]
    refine ⟨?_, hd⟩
    intro c hc v hv hvc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ha c hc hvc
    · exact hb c hc hvc


theorem filter_ne_self_of_disj {x : List String} {rest : List (List String)} {a : String}
    (hd : Disj (x :: rest)) (hax : a ∈ x) :
    rest.filter (fun c => c != x) = rest := by
  rw [List.filter_eq_self]
  intro c hc
  have h := (List.pairwise_cons.mp hd).1 c hc
  simp only [bne_iff_ne, ne_eq]
  intro e
  subst e
  exact h a hax hax

/-- A chain step: `a` is the first vertex of the first component and `b` is
in no component. -/
theorem addEdge_head_left {a b : String} {xs : List String} {rest : List (List String)}
    (hd : Disj ((a :: xs) :: rest))
    (hb : ((a :: xs) :: rest).find? (fun c => c.contains b) = none) :
    addEdge ((a :: xs) :: rest) a b = some ((b :: a :: xs) :: rest) := by
  have hfa : ((a :: xs) :: rest).find? (fun c => c.contains a) = some (a :: xs) := by
    simp
  unfold addEdge
  simp only [hfa, hb]
  rw [List.filter_cons]
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
  rw [filter_ne_self_of_disj hd (List.mem_cons_self ..)]

/-- The same step in the other direction: `b` is the first vertex of the
first component and `a` is in no component. -/
theorem addEdge_head_right {a b : String} {ys : List String} {rest : List (List String)}
    (hd : Disj ((b :: ys) :: rest))
    (ha : ((b :: ys) :: rest).find? (fun c => c.contains a) = none) :
    addEdge ((b :: ys) :: rest) a b = some ((a :: b :: ys) :: rest) := by
  have hfb : ((b :: ys) :: rest).find? (fun c => c.contains b) = some (b :: ys) := by
    simp
  unfold addEdge
  simp only [hfb, ha]
  rw [List.filter_cons]
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
  rw [filter_ne_self_of_disj hd (List.mem_cons_self ..)]

/-- `addEdge` with the set of covered vertices beside it. When neither end is
covered, the two `find?` scans are skipped; when one end is the first vertex
of the first component and the other is not covered (one step along a
chain), the scan and the `filter` are skipped. -/
def addEdgeSeen (comps : List (List String)) (seen : Std.HashSet String) (a b : String) :
    Option (List (List String)) :=
  if !seen.contains a && !seen.contains b then some ([a, b] :: comps)
  else
    match comps with
    | (h :: xs) :: rest =>
      if h == a && !seen.contains b then some ((b :: h :: xs) :: rest)
      else if h == b && !seen.contains a then some ((a :: h :: xs) :: rest)
      else addEdge comps a b
    | _ => addEdge comps a b

/-- `componentsOf` as a loop that carries the covered vertices. -/
def componentsOfLoop : List (String × String) → List (List String) → Std.HashSet String →
    Option (List (List String))
  | [], comps, _ => some comps
  | (a, b) :: rest, comps, seen =>
    match addEdgeSeen comps seen a b with
    | none => none
    | some comps' => componentsOfLoop rest comps' ((seen.insert a).insert b)

theorem addEdgeSeen_eq {comps : List (List String)} {seen : Std.HashSet String} {a b : String}
    (hs : ∀ v, seen.contains v = true ↔ Covered comps v) (hd : Disj comps) :
    addEdgeSeen comps seen a b = addEdge comps a b := by
  have hnc : ∀ v, seen.contains v = false →
      comps.find? (fun c => c.contains v) = none := fun v hv =>
    find?_none_of_not_covered (fun hc => by have := (hs v).mpr hc; simp_all)
  unfold addEdgeSeen
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    unfold addEdge
    simp only [hnc a h.1, hnc b h.2]
  · split
    · rename_i h xs rest _
      split
      · rename_i hh
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hh
        obtain ⟨rfl, hb⟩ := hh
        exact (addEdge_head_left hd (hnc b hb)).symm
      · split
        · rename_i hh
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hh
          obtain ⟨rfl, ha⟩ := hh
          exact (addEdge_head_right hd (hnc a ha)).symm
        · rfl
    · rfl

theorem componentsOfLoop_eq : ∀ (edges : List (String × String)) (comps : List (List String))
    (seen : Std.HashSet String), (∀ v, seen.contains v = true ↔ Covered comps v) → Disj comps →
    componentsOfLoop edges comps seen = edges.foldlM (fun comps (a, b) => addEdge comps a b) comps
  | [], comps, seen, _, _ => by simp [componentsOfLoop]
  | (a, b) :: rest, comps, seen, hs, hd => by
    simp only [componentsOfLoop, List.foldlM_cons, addEdgeSeen_eq hs hd]
    cases h : addEdge comps a b with
    | none => rfl
    | some comps' =>
      simp only
      apply componentsOfLoop_eq _ _ _ _ (addEdge_disj hd h)
      intro v
      rw [addEdge_covered h v, Std.HashSet.contains_insert, Std.HashSet.contains_insert]
      simp only [Bool.or_eq_true, beq_iff_eq, hs v]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inr h1.symm)
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inl h1
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inl h1.symm

def componentsOfFast (edges : List (String × String)) : Option (List (List String)) :=
  componentsOfLoop edges [] ∅

@[csimp] theorem componentsOf_eq_fast : @componentsOf = @componentsOfFast := by
  funext edges
  simp only [componentsOf, componentsOfFast]
  exact (componentsOfLoop_eq edges [] ∅ (fun v => by simp [Covered]) List.Pairwise.nil).symm

#print axioms componentsOf_eq_fast

/-! The loop answers as the fold on disjoint pairs, a chain, a merge of two
components, a cycle (`none`), a parallel edge (`none`) and a loop on a new
vertex (the fold makes it a component, as before). -/
private def foldComps (es : List (String × String)) : Option (List (List String)) :=
  es.foldlM (fun comps (a, b) => addEdge comps a b) []
#guard componentsOf [("a", "b"), ("c", "d"), ("e", "f")] == foldComps [("a", "b"), ("c", "d"), ("e", "f")]
#guard componentsOf [("a", "b"), ("c", "d"), ("e", "f")] == some [["e", "f"], ["c", "d"], ["a", "b"]]
#guard componentsOf [("a", "b"), ("b", "c"), ("c", "d")] == foldComps [("a", "b"), ("b", "c"), ("c", "d")]
#guard componentsOf [("a", "b"), ("c", "d"), ("b", "c")] == foldComps [("a", "b"), ("c", "d"), ("b", "c")]
#guard componentsOf [("a", "b"), ("b", "c"), ("c", "a")] == none
#guard foldComps [("a", "b"), ("b", "c"), ("c", "a")] == none
#guard componentsOf [("a", "b"), ("a", "b")] == none
#guard componentsOf [("a", "a")] == foldComps [("a", "a")]
#guard componentsOf [("a", "a")] == some [["a", "a"]]
#guard componentsOf [("b", "a"), ("c", "b"), ("d", "c")] == foldComps [("b", "a"), ("c", "b"), ("d", "c")]
#guard componentsOf [("a", "b"), ("b", "c"), ("x", "y"), ("c", "d"), ("y", "z"), ("d", "x")] ==
  foldComps [("a", "b"), ("b", "c"), ("x", "y"), ("c", "d"), ("y", "z"), ("d", "x")]
#guard componentsOf [("a", "b"), ("b", "c"), ("c", "a")] == foldComps [("a", "b"), ("b", "c"), ("c", "a")]
#guard componentsOf [("a", "b"), ("b", "c"), ("b", "a")] == none

/-- Restrictions on the usage of anonymous individuals (§11.2). -/
def anonymousIndividualViolations (g : Graph) (d : DeclIndex) : List String :=
  let sameDiff := g.filterMap (fun t =>
    if (t.p.val == owlSameAsP || t.p.val == owlDifferentFromP) &&
       (isBnodeSubject t.s || isBnodeTerm t.o)
    then some "anonymous-individual-in-sameAs-or-differentFrom" else none)
  let allDifferent := (subjectsTyped g (nsOwl ++ "AllDifferent")).flatMap (fun n =>
    [owlMembersP, owlDistinctMembersP].flatMap (fun p =>
      match findObjectSp g n p with
      | some l =>
          if (collectionMembers g l g.length).any isBnodeTerm
          then ["anonymous-individual-in-AllDifferent"] else []
      | none => []))
  let negative := (subjectsTyped g (nsOwl ++ "NegativePropertyAssertion")).flatMap (fun n =>
    [owlSourceIndP, owlTargetIndP].flatMap (fun p =>
      match findObjectSp g n p with
      | some (.bnode _) => ["anonymous-individual-in-negative-assertion"]
      | _ => []))
  let oneOf := g.filterMap (fun t =>
    if t.p.val == owlOneOfP && !(d.datatype.contains (subjKey t.s)) &&
       (collectionMembers g t.o g.length).any isBnodeTerm
    then some "anonymous-individual-in-ObjectOneOf" else none)
  let hasValue := g.filterMap (fun t =>
    if t.p.val == owlHasValueP && isBnodeTerm t.o
    then some "anonymous-individual-in-ObjectHasValue" else none)
  -- the anonymous individual graph F
  let assertion := fun (t : Triple) => d.objProp.contains ("I" ++ t.p.val)
  let edges : List (String × String) := g.filterMap (fun t =>
    match t.s, t.o with
    | .bnode a, .bnode b => if assertion t then some ("B" ++ a, "B" ++ b) else none
    | _, _ => none)
  let namedLinks := fun (k : String) => (g.filter (fun t =>
    assertion t &&
    ((subjKey t.s == k && (match t.o with | .iri _ => true | _ => false)) ||
     (termKeyDl t.o == some k && (match t.s with | .iri _ => true | _ => false))))).length
  let verts : List String := dedupStrs (g.flatMap (fun t =>
    if assertion t then
      (match t.s with | .bnode b => ["B" ++ b] | _ => []) ++
      (match t.o with | .bnode b => ["B" ++ b] | _ => [])
    else []))
  let forest :=
    match componentsOf edges with
    | none => ["anonymous-individuals-not-a-forest"]
    | some comps =>
        let isolated := verts.filter (fun v => !(comps.any (fun c => c.contains v)))
        (comps ++ isolated.map (fun v => [v])).filterMap (fun c =>
          if c.any (fun v => namedLinks v ≤ 1) then none
          else some "anonymous-individual-tree-without-leaf")
  sameDiff ++ allDifferent ++ negative ++ oneOf ++ hasValue ++ forest

/-- All of §11.2 over one graph. -/
def globalRestrictionViolations (g : Graph) (d : DeclIndex) : List String :=
  let ns := nonsimpleKeys g
  topDataIssues g d ++ datatypeDefinitionViolations g d ++
  simpleRoleViolations g ns ++ regularityViolations g ++
  anonymousIndividualViolations g d

private def body (g0 : Graph) : List String :=
  let g := dropTable5Redundant g0
  let d := buildDeclIndex g
  let perTriple := g.flatMap (tripleViolations g d)
  perTriple ++ punningViolations d ++ globalRestrictionViolations g d

private def checkBody (check : Graph → List String) (g : Option Graph) : List String :=
  match g with
  | none => ["rdf12-term-in-owl2-document"]
  | some ts => check ts

def graphBodyViolations (g : Graph) : List String := checkBody body (documentRows g)

theorem graphBodyViolations_congr {g h : Graph} (same : GraphDen.ofList g = .ofList h) :
    graphBodyViolations g = graphBodyViolations h :=
  congrArg (checkBody body) (documentRows_congr same)

/-! ## The species verdict -/

private def docIssues (check : Graph → List String) (doc merged : Option Graph)
    (premiseRoots : List String) (available : Option (List String)) : List String :=
  match doc, merged with
  | some d, some m =>
    docHeaderViolations d ++ check m ++
    unresolvedImportViolations available (premiseRoots ++ rootOntologyKeys d) m
  | _, _ => ["rdf12-term-in-owl2-document"]

private def speciesIssues (check : Graph → List String) (pDoc pMerged : Graph)
    (hasConclusion : Bool) (cDoc uMerged : Graph) (available : Option (List String)) :
    List String :=
  let p := documentRows pDoc
  (docIssues check p (documentRows pMerged) [] available).map (fun v => "premise: " ++ v) ++
  (if hasConclusion then
     (docIssues check (documentRows cDoc) (documentRows uMerged)
        (rootOntologyKeys (p.getD [])) available).map (fun v => "conclusion: " ++ v)
   else [])

/-- `pDoc` is the premise document alone, `pMerged` the premise with its
    `owl:imports` closure, `cDoc` the conclusion document alone, and
    `uMerged` premise plus conclusion plus imports.

    The conclusion's entity typing is checked against the UNION — the
    corpus convention lets a conclusion use premise vocabulary — while
    its header discipline is its own document's. -/
def speciesViolations (pDoc pMerged : Graph) (hasConclusion : Bool)
    (cDoc uMerged : Graph) (available : Option (List String) := none) : List String :=
  speciesIssues body pDoc pMerged hasConclusion cDoc uMerged available

def speciesIsDl (pDoc pMerged : Graph) (hasConclusion : Bool)
    (cDoc uMerged : Graph) (available : Option (List String) := none) : Bool :=
  (speciesViolations pDoc pMerged hasConclusion cDoc uMerged available).isEmpty

theorem speciesViolations_congr {p p' pm pm' c c' u u' : Graph}
    (hp : GraphDen.ofList p = .ofList p') (hpm : GraphDen.ofList pm = .ofList pm')
    (hc : GraphDen.ofList c = .ofList c') (hu : GraphDen.ofList u = .ofList u')
    (hasConclusion : Bool) (available : Option (List String)) :
    speciesViolations p pm hasConclusion c u available =
    speciesViolations p' pm' hasConclusion c' u' available := by
  unfold speciesViolations speciesIssues
  rw [documentRows_congr hp, documentRows_congr hpm, documentRows_congr hc,
    documentRows_congr hu]

theorem speciesIsDl_congr {p p' pm pm' c c' u u' : Graph}
    (hp : GraphDen.ofList p = .ofList p') (hpm : GraphDen.ofList pm = .ofList pm')
    (hc : GraphDen.ofList c = .ofList c') (hu : GraphDen.ofList u = .ofList u')
    (hasConclusion : Bool) (available : Option (List String)) :
    speciesIsDl p pm hasConclusion c u available =
    speciesIsDl p' pm' hasConclusion c' u' available :=
  congrArg List.isEmpty (speciesViolations_congr hp hpm hc hu hasConclusion available)

/-- For graphs obtained from OWL 2 Functional Syntax
    (`test:normativeSyntax FUNCTIONAL`): a successful parse proves the
    `Ontology(…)` header syntactically, so only the body checks apply. -/
def speciesViolationsFunctional (p : Graph) (hasConclusion : Bool) (u : Graph) :
    List String :=
  (graphBodyViolations p).map (fun v => "premise: " ++ v) ++
  (if hasConclusion then (graphBodyViolations u).map (fun v => "conclusion: " ++ v)
   else [])

def speciesIsDlFunctional (p : Graph) (hasConclusion : Bool) (u : Graph) : Bool :=
  (speciesViolationsFunctional p hasConclusion u).isEmpty


theorem speciesViolationsFunctional_congr {p p' u u' : Graph}
    (hp : GraphDen.ofList p = .ofList p') (hu : GraphDen.ofList u = .ofList u')
    (hasConclusion : Bool) :
    speciesViolationsFunctional p hasConclusion u =
    speciesViolationsFunctional p' hasConclusion u' := by
  unfold speciesViolationsFunctional
  rw [graphBodyViolations_congr hp, graphBodyViolations_congr hu]

theorem speciesIsDlFunctional_congr {p p' u u' : Graph}
    (hp : GraphDen.ofList p = .ofList p') (hu : GraphDen.ofList u = .ofList u')
    (hasConclusion : Bool) :
    speciesIsDlFunctional p hasConclusion u = speciesIsDlFunctional p' hasConclusion u' :=
  congrArg List.isEmpty (speciesViolationsFunctional_congr hp hu hasConclusion)

/-! ## Build-time checks

Every check above gets a MINIMAL PAIR: a graph that passes and the same
graph perturbed so that exactly one check fires. A checker whose tests
only ever showed violations would not distinguish "rejects everything"
from "rejects the right thing". -/

section Checks

/-- A `WfIri` from a fixture string. Every string the checks below use
    is a real IRI; the fallback exists only so the helper is total. -/
private def i (s : String) : WfIri :=
  if h : isIri s then ⟨s, h⟩
  else ⟨"http://example.org/not-an-iri", by simp [isIri, String.isEmpty]⟩
private def ti (s : String) : Term := .iri (i s)
private def si (s : String) : Subject := .iri (i s)
private def tr (s p o : String) : Triple := ⟨si s, i p, ti o⟩
private def trb (s p : String) (b : String) : Triple := ⟨si s, i p, .bnode b⟩
/-- A plain typed literal. An ill-formed combination becomes a blank
    node rather than needing a proof; no fixture below produces one. -/
private def litT (lex dt : String) : Term :=
  let l : Literal := { lexicalForm := lex, datatype := i dt,
                       langTag := none, direction := none }
  if h : literalWf l then .literal ⟨l, h⟩ else .bnode "ill-formed-literal"

private def trlit (s p lex dt : String) : Triple := ⟨si s, i p, litT lex dt⟩

private def ex (s : String) : String := "http://example.org/" ++ s

/-! ### A well-formed minimal ontology passes every check -/

private def okGraph : Graph :=
  [ tr (ex "o") rdfTypeP owlOntologyC
  , tr (ex "C") rdfTypeP owlClassC
  , tr (ex "p") rdfTypeP owlObjPropC
  , tr (ex "a") rdfTypeP (ex "C")
  , tr (ex "a") (ex "p") (ex "b")
  , tr (ex "b") rdfTypeP owlClassC ]

#guard docHeaderViolations okGraph == []
#guard graphBodyViolations okGraph == []
#guard speciesIsDl okGraph okGraph false [] []

/-! ### 1. A reserved-vocabulary subject is a redefinition -/

#guard graphBodyViolations (okGraph ++ [tr (nsOwl ++ "Thing") rdfTypeP owlClassC]) == []
#guard (graphBodyViolations (okGraph ++ [tr (nsOwl ++ "Class") rdfTypeP owlClassC])).any
         (fun v => v.startsWith "reserved-vocabulary-subject")

/-! ### 2. An undeclared assertion predicate -/

#guard (graphBodyViolations (okGraph ++ [tr (ex "a") (ex "q") (ex "b")])).any
         (fun v => v.startsWith "untyped-predicate")
#guard (graphBodyViolations (okGraph ++ [tr (ex "a") (ex "q") (ex "b"),
          tr (ex "q") rdfTypeP owlObjPropC])).all
         (fun v => !v.startsWith "untyped-predicate")

/-! A built-in annotation property needs no declaration. -/

#guard graphBodyViolations (okGraph ++
  [trlit (ex "a") (nsRdfs ++ "label") "hello" (nsXsd ++ "string")]) == []

/-! ### 3. `rdf:type` object discipline -/

#guard (graphBodyViolations (okGraph ++ [tr (ex "a") rdfTypeP (ex "Undeclared")])).any
         (fun v => v.startsWith "untyped-class")
#guard (graphBodyViolations (okGraph ++
          [trlit (ex "a") rdfTypeP "x" (nsXsd ++ "string")])).contains
         "literal-as-type-object"
#guard (graphBodyViolations (okGraph ++ [trb (ex "a") rdfTypeP "b1"])).contains
         "undefined-bnode-class-expression"

/-! ### 4. `owl:onProperty` must name a property -/

#guard (graphBodyViolations (okGraph ++
          [trb (ex "R") rdfTypeP "r1", tr (ex "R") owlOnPropertyP (ex "notAProp")])).any
         (fun v => v.startsWith "untyped-onProperty")

/-! ### 5. An object property with a literal object -/

#guard (graphBodyViolations (okGraph ++
          [trlit (ex "a") (ex "p") "x" (nsXsd ++ "string")])).any
         (fun v => v.startsWith "object-property-with-literal-object")

/-! ### 6. A literal's datatype must be usable in DL -/

#guard graphBodyViolations (okGraph ++
  [trlit (ex "a") (nsRdfs ++ "comment") "x" (nsXsd ++ "string")]) == []
#guard (graphBodyViolations (okGraph ++
          [trlit (ex "a") (nsRdfs ++ "comment") "x" (ex "myType")])).any
         (fun v => v.startsWith "undefined-datatype")

/-! ### 8. An `rdf:List` node carries exactly one `rdf:first` and one
    `rdf:rest` -/

private def listOk : Graph :=
  okGraph ++ [trb (ex "L") rdfFirstP "n1", trb (ex "L") rdfRestP "n2"]
private def listBad : Graph :=
  listOk ++ [trb (ex "L") rdfFirstP "n3"]

#guard (graphBodyViolations listOk).all (fun v => v != "malformed-rdf-list-node")
#guard (graphBodyViolations listBad).contains "malformed-rdf-list-node"

/-! ### Punning: the same IRI as object AND data property -/

#guard (graphBodyViolations (okGraph ++ [tr (ex "p") rdfTypeP owlDataPropC])).any
         (fun v => v.startsWith "illegal-punning-object-data-property")

/-! A BLANK NODE typed both `owl:Class` and `owl:Restriction` is
    legitimate, which is what the `"I"` key prefix protects. -/

#guard (graphBodyViolations (okGraph ++
          [⟨.bnode "x", i rdfTypeP, ti owlClassC⟩,
           ⟨.bnode "x", i rdfTypeP, ti owlRestrictionC⟩])).all
         (fun v => !v.startsWith "illegal-punning")

/-! ### The header discipline -/

#guard docHeaderViolations [tr (ex "a") (ex "p") (ex "b")] == ["no-ontology-header"]
#guard docHeaderViolations [tr (ex "a") rdfTypeP (ex "C")] == []
#guard docHeaderViolations
  [tr (ex "o1") rdfTypeP owlOntologyC, tr (ex "o2") rdfTypeP owlOntologyC]
  == ["multiple-root-ontology-headers"]

/-! An imported second header is not a second ROOT. -/

#guard docHeaderViolations
  [tr (ex "o1") rdfTypeP owlOntologyC, tr (ex "o2") rdfTypeP owlOntologyC,
   tr (ex "o1") owlImportsP (ex "o2")] == []

/-! ### Table 5: legacy typings are dropped only when redundant

OWL 2 Mapping to RDF Graphs §3.1.2, Table 5. `okGraph` declares `C` as
`owl:Class` and `p` as `owl:ObjectProperty`. -/

-- redundant: C is also an owl:Class
#guard graphBodyViolations (okGraph ++ [tr (ex "C") rdfTypeP rdfsClassC]) == []
-- not redundant: D carries only the legacy typing
#guard (graphBodyViolations (okGraph ++ [tr (ex "D") rdfTypeP rdfsClassC])).any
         (fun v => v.startsWith "reserved-vocabulary-as-class")
-- redundant: p is also an owl:ObjectProperty
#guard graphBodyViolations (okGraph ++ [tr (ex "p") rdfTypeP rdfPropertyC]) == []
-- not redundant: q carries only the legacy typing
#guard (graphBodyViolations (okGraph ++ [tr (ex "q") rdfTypeP rdfPropertyC])).any
         (fun v => v.startsWith "reserved-vocabulary-as-class")
-- redundant: the list node has rdf:first and rdf:rest
#guard graphBodyViolations (okGraph ++
         [tr (ex "L") rdfTypeP rdfListC, trb (ex "L") rdfFirstP "n1",
          tr (ex "L") rdfRestP rdfNilI]) == []
-- not redundant: no list structure on the node
#guard (graphBodyViolations (okGraph ++ [tr (ex "L2") rdfTypeP rdfListC])).any
         (fun v => v.startsWith "reserved-vocabulary-as-class")
-- A restriction typed owl:Class is one class expression: the owl:Class
-- copy is redundant.
#guard (graphBodyViolations (okGraph ++
          [⟨.bnode "r", i rdfTypeP, ti owlClassC⟩,
           ⟨.bnode "r", i rdfTypeP, ti owlRestrictionC⟩,
           ⟨.bnode "r", i owlOnPropertyP, ti (ex "p")⟩])).all
         (fun v => !v.startsWith "reserved-vocabulary-as-class")

/-! ### CP 2.1: every `owl:imports` target must be retrievable -/

private def importing : Graph := okGraph ++ [tr (ex "o") owlImportsP (ex "i")]

#guard unresolvedImportViolations none [] importing == []
#guard unresolvedImportViolations (some []) [] importing
         == ["unresolved-import: http://example.org/i"]
#guard unresolvedImportViolations (some [ex "i"]) [] importing == []
#guard speciesIsDl importing importing false [] [] none
#guard !speciesIsDl importing importing false [] [] (some [])
#guard speciesIsDl importing importing false [] [] (some [ex "i"])

-- A document is retrievable at its own ontology IRI (§3.2), so an
-- import that points back at the root header resolves (cyclic imports
-- are allowed) ...
private def selfImport : Graph := okGraph ++ [tr (ex "o") owlImportsP (ex "o")]
#guard speciesIsDl selfImport selfImport false [] [] (some [])
-- ... but a nested, typed import object is not a root header and does
-- not make its own IRI retrievable.
private def nestedImport : Graph :=
  okGraph ++ [tr (ex "o") owlImportsP (ex "n"), tr (ex "n") rdfTypeP owlOntologyC]
#guard rootOntologyKeys nestedImport == ["Ihttp://example.org/o"]
#guard !speciesIsDl nestedImport nestedImport false [] [] (some [])
#guard speciesIsDl nestedImport nestedImport false [] [] (some [ex "n"])

/-! ### Structural Specification §11: the global restrictions

Each clause has a pair: a graph that breaks it and the nearest graph that
does not. `okGraph` declares the object property `p`. -/

private def exI (s : String) : Term := ti (ex s)

/-- Declared object properties. -/
private def objProps (ns : List String) : Graph :=
  ns.map (fun n => tr (ex n) rdfTypeP owlObjPropC)

/-- `T(SEQ y1 ... yn)`: the list cells carry the label prefix `pfx`. -/
private def listTriples (pfx : String) : List Term → Term × Graph
  | [] => (ti rdfNilI, [])
  | x :: xs =>
      let (rest, g) := listTriples pfx xs
      let lbl := pfx ++ toString xs.length
      (.bnode lbl, ⟨.bnode lbl, i rdfFirstP, x⟩ :: ⟨.bnode lbl, i rdfRestP, rest⟩ :: g)

/-- `sup owl:propertyChainAxiom (x1 ... xn)`. -/
private def chainAx (sup : String) (xs : List Term) : Graph :=
  let (h, g) := listTriples ("ch" ++ sup) xs
  ⟨si (ex sup), i owlChainP, h⟩ :: g

/-- A restriction `r` on `prop` with one extra triple. -/
private def restr (r prop pred : String) (o : Term) : Graph :=
  [⟨.bnode r, i rdfTypeP, ti owlRestrictionC⟩, ⟨.bnode r, i owlOnPropertyP, exI prop⟩,
   ⟨.bnode r, i pred, o⟩]

private def two : Term := litT "2" (nsXsd ++ "nonNegativeInteger")

private def hasV (g : Graph) (prefix_ : String) : Bool :=
  (graphBodyViolations g).any (fun v => v.startsWith prefix_)

private def trans (n : String) : Triple := tr (ex n) rdfTypeP (nsOwl ++ "TransitiveProperty")

/-! #### Simple roles -/

private def nsSimple : Graph := okGraph ++ objProps ["q", "s"]

-- a transitive property is not simple, so a cardinality restriction on it breaks §11.2 ...
#guard hasV (nsSimple ++ [trans "q"] ++ restr "r1" "q" (nsOwl ++ "minCardinality") two)
  "non-simple-property-in-restriction"
-- ... the same restriction on a simple property does not ...
#guard !(hasV (nsSimple ++ [trans "q"] ++ restr "r1" "p" (nsOwl ++ "minCardinality") two)
  "non-simple-property-in-restriction")
-- ... and a transitive property under no restriction is fine
#guard (graphBodyViolations (nsSimple ++ [trans "q"])).isEmpty
-- non-simplicity propagates UP the hierarchy: q is transitive, q is a sub-property of s
#guard hasV (nsSimple ++ [trans "q", tr (ex "q") (nsRdfs ++ "subPropertyOf") (ex "s")] ++
  restr "r1" "s" (nsOwl ++ "maxCardinality") two) "non-simple-property-in-restriction"
-- ... and not down: s is a sub-property of the transitive q, s stays simple
#guard !(hasV (nsSimple ++ [trans "q", tr (ex "s") (nsRdfs ++ "subPropertyOf") (ex "q")] ++
  restr "r1" "s" (nsOwl ++ "maxCardinality") two) "non-simple-property-in-restriction")
-- equivalence propagates both ways
#guard hasV (nsSimple ++ [trans "q", tr (ex "s") (nsOwl ++ "equivalentProperty") (ex "q")] ++
  restr "r1" "s" (nsOwl ++ "cardinality") two) "non-simple-property-in-restriction"
-- the inverse of a non-simple property is non-simple
#guard hasV (nsSimple ++ [trans "q", tr (ex "s") owlInverseOfP (ex "q")] ++
  restr "r1" "s" (nsOwl ++ "minCardinality") two) "non-simple-property-in-restriction"
-- a restriction on an ObjectInverseOf( q ) expression counts as one on q
#guard hasV (nsSimple ++ [trans "q", ⟨.bnode "iq", i owlInverseOfP, exI "q"⟩] ++
  [⟨.bnode "r1", i rdfTypeP, ti owlRestrictionC⟩, ⟨.bnode "r1", i owlOnPropertyP, .bnode "iq"⟩,
   ⟨.bnode "r1", i (nsOwl ++ "minCardinality"), two⟩]) "non-simple-property-in-restriction"
-- a chain-defined property is not simple; its operands are
#guard hasV (nsSimple ++ chainAx "q" [exI "p", exI "s"] ++
  restr "r1" "q" (nsOwl ++ "minCardinality") two) "non-simple-property-in-restriction"
#guard !(hasV (nsSimple ++ chainAx "q" [exI "p", exI "s"] ++
  restr "r1" "p" (nsOwl ++ "minCardinality") two) "non-simple-property-in-restriction")
-- owl:topObjectProperty is composite
#guard hasV (nsSimple ++
  [⟨.bnode "r1", i rdfTypeP, ti owlRestrictionC⟩,
   ⟨.bnode "r1", i owlOnPropertyP, ti (nsOwl ++ "topObjectProperty")⟩,
   ⟨.bnode "r1", i (nsOwl ++ "minCardinality"), two⟩]) "non-simple-property-in-restriction"
-- ObjectHasSelf
#guard hasV (nsSimple ++ [trans "q"] ++ restr "r1" "q" owlHasSelfP (litT "true" (nsXsd ++ "boolean")))
  "non-simple-property-in-restriction"
#guard !(hasV (nsSimple ++ restr "r1" "q" owlHasSelfP (litT "true" (nsXsd ++ "boolean")))
  "non-simple-property-in-restriction")
-- the characteristics of the second list of §11.2
#guard hasV (nsSimple ++ [trans "q", tr (ex "q") rdfTypeP (nsOwl ++ "FunctionalProperty")])
  "non-simple-property-in-characteristic"
#guard hasV (nsSimple ++ [trans "q", tr (ex "q") rdfTypeP (nsOwl ++ "InverseFunctionalProperty")])
  "non-simple-property-in-characteristic"
#guard hasV (nsSimple ++ [trans "q", tr (ex "q") rdfTypeP (nsOwl ++ "IrreflexiveProperty")])
  "non-simple-property-in-characteristic"
#guard hasV (nsSimple ++ [trans "q", tr (ex "q") rdfTypeP (nsOwl ++ "AsymmetricProperty")])
  "non-simple-property-in-characteristic"
-- ObjectInverseOf(q) can occur on either side of the simplicity check.
private def inverseQ : Triple := ⟨.bnode "iq", i owlInverseOfP, exI "q"⟩
private def inverseQType (ty : String) : Triple := ⟨.bnode "iq", i rdfTypeP, ti ty⟩
private def qFunctional := tr (ex "q") rdfTypeP owlFunctionalPropC
private def inverseFunctionalQ := nsSimple ++ [inverseQ, inverseQType owlFunctionalPropC]
private def badInverseFunctional := inverseFunctionalQ ++ [trans "q"]
private def badInverseTransitive := nsSimple ++
  [inverseQ, inverseQType (nsOwl ++ "TransitiveProperty"), qFunctional]
private def qError := ["non-simple-property-in-characteristic: I" ++ ex "q"]

#guard graphBodyViolations badInverseFunctional == qError
#guard graphBodyViolations badInverseTransitive == qError
#guard !speciesIsDl badInverseFunctional badInverseFunctional false [] []
#guard !speciesIsDl badInverseTransitive badInverseTransitive false [] []
#guard graphBodyViolations inverseFunctionalQ == []
#guard graphBodyViolations (inverseFunctionalQ ++ [trans "s"]) == []
#guard simpleRoleCharacteristics.all fun ty =>
  graphBodyViolations (nsSimple ++ [inverseQ, inverseQType ty, trans "q"]) == qError
#guard (hierarchyEdges [inverseQ, inverseQType (nsOwl ++ "SymmetricProperty")]).contains
  (⟨"I" ++ ex "q", true⟩, ⟨"I" ++ ex "q", false⟩)

-- An inverse target of a property chain is composite, as is its named inverse.
private def inverseChain :=
  let (head, rows) := listTriples "inverseChain" [exI "p", exI "s"]
  nsSimple ++ [inverseQ, ⟨.bnode "iq", i owlChainP, head⟩] ++ rows
#guard graphBodyViolations inverseChain == []
#guard graphBodyViolations (inverseChain ++ [qFunctional]) == qError
#guard graphBodyViolations (inverseChain ++ [inverseQType owlFunctionalPropC]) == qError

-- reflexive and symmetric are not in the list
#guard !(hasV (nsSimple ++ [trans "q", tr (ex "q") rdfTypeP (nsOwl ++ "ReflexiveProperty")])
  "non-simple-property")
-- a simple property may carry them
#guard !(hasV (nsSimple ++ [tr (ex "s") rdfTypeP (nsOwl ++ "FunctionalProperty")])
  "non-simple-property")
-- disjointness
#guard hasV (nsSimple ++ [trans "q", tr (ex "p") (nsOwl ++ "propertyDisjointWith") (ex "q")])
  "non-simple-property-in-disjointness"
#guard !(hasV (nsSimple ++ [trans "q", tr (ex "p") (nsOwl ++ "propertyDisjointWith") (ex "s")])
  "non-simple-property-in-disjointness")
-- symmetry links a property to its inverse, which is composite when it is transitive
#guard hasV (nsSimple ++ [trans "q", tr (ex "q") rdfTypeP (nsOwl ++ "SymmetricProperty")] ++
  restr "r1" "q" (nsOwl ++ "minCardinality") two) "non-simple-property-in-restriction"

/-! #### Regularity of the property hierarchy -/

private def regV (g : Graph) : Bool := hasV g "irregular-property-hierarchy"

private def hier : Graph := okGraph ++ objProps ["hasFather", "hasBrother", "hasUncle",
  "hasChild", "hasWife", "hasAuntInLaw", "c", "s", "t"]

-- the acyclic example of §11.2
#guard !(regV (hier ++ chainAx "hasUncle" [exI "hasFather", exI "hasBrother"]
                    ++ chainAx "hasAuntInLaw" [exI "hasUncle", exI "hasWife"]))
-- the cyclic example of §11.2
#guard regV (hier ++ chainAx "hasUncle" [exI "hasFather", exI "hasBrother"]
                  ++ chainAx "hasBrother" [exI "hasChild", exI "hasUncle"])
-- the three allowed self-referential forms: R o R, R o S, S o R
#guard !(regV (hier ++ chainAx "c" [exI "c", exI "c"]))
#guard !(regV (hier ++ chainAx "c" [exI "c", exI "s"]))
#guard !(regV (hier ++ chainAx "c" [exI "s", exI "c"]))
-- the target in the middle, or at both ends of a longer chain, is cyclic
#guard regV (hier ++ chainAx "c" [exI "s", exI "c", exI "t"])
#guard regV (hier ++ chainAx "c" [exI "c", exI "s", exI "c"])
-- a chain whose first operand is the INVERSE of the target is not the form R o S
#guard regV (hier ++ [⟨.bnode "ic", i owlInverseOfP, exI "c"⟩] ++
  chainAx "c" [.bnode "ic", exI "s"])
-- Use an absolute IRI for both occurrences of the target. chainAx takes a local name.
private def interiorGraph (sup : String) : Graph :=
  let (h, g) := listTriples "inside" [exI "s", ti sup, exI "t"]
  hier ++ (⟨si sup, i owlChainP, h⟩ :: g)
private def topInterior := interiorGraph owlTopObjectP
private def ordinaryInterior := interiorGraph (ex "c")

#guard graphBodyViolations topInterior == []
#guard speciesIsDl topInterior topInterior false [] []
#guard hasV ordinaryInterior "property-inside-own-chain"
#guard regV ordinaryInterior
#guard !speciesIsDl ordinaryInterior ordinaryInterior false [] []
-- a sub-property axiom that closes the cycle: c o s ⊑ t, t ⊑ c needs c < t but t →* c
#guard regV (hier ++ chainAx "t" [exI "c", exI "s"] ++ [tr (ex "t") (nsRdfs ++ "subPropertyOf") (ex "c")])
-- the other direction is regular
#guard !(regV (hier ++ chainAx "t" [exI "c", exI "s"] ++ [tr (ex "c") (nsRdfs ++ "subPropertyOf") (ex "t")]))

/-! #### owl:topDataProperty and datatype definitions -/

private def dataG : Graph := okGraph ++
  [tr (ex "d") rdfTypeP owlDataPropC, tr (ex "D1") rdfTypeP (nsRdfs ++ "Datatype"),
   tr (ex "D2") rdfTypeP (nsRdfs ++ "Datatype")]

#guard !(hasV (dataG ++ [tr (ex "d") (nsRdfs ++ "subPropertyOf") (nsOwl ++ "topDataProperty")])
  "top-data-property-misused")
#guard hasV (dataG ++ [tr (nsOwl ++ "topDataProperty") (nsRdfs ++ "subPropertyOf") (ex "d")])
  "top-data-property-misused"
#guard hasV (dataG ++ [tr (ex "a") (nsOwl ++ "topDataProperty") (ex "b")])
  "top-data-property-misused"

-- The metadata repeats an existing triple. Keep it separate so a
-- dangling reference can be tested by omitting that triple.
private def reification (b kind : String) (t : Triple) : Graph :=
  [⟨.bnode b, i rdfTypeP, ti (nsOwl ++ kind)⟩,
   ⟨.bnode b, i (nsOwl ++ "annotatedSource"), t.s.toTerm⟩,
   ⟨.bnode b, i (nsOwl ++ "annotatedProperty"), .iri t.p⟩,
   ⟨.bnode b, i (nsOwl ++ "annotatedTarget"), t.o⟩]

private def annGraph : Graph := okGraph ++
  [tr (ex "d") rdfTypeP owlDataPropC, tr (ex "note") rdfTypeP owlAnnPropC]
private def topDataAnnotations : Graph :=
  let sub := tr (ex "d") rdfsSubPropertyOfP owlTopDataP
  let note : Triple := ⟨.bnode "ax", i (ex "note"), ti owlTopDataP⟩
  let about := tr owlTopDataP (nsRdfs ++ "seeAlso") (ex "C")
  annGraph ++ [sub, note, about, tr (ex "note") rdfsDomainP owlTopDataP,
      tr (ex "note") rdfsRangeP owlTopDataP,
      ⟨.bnode "nested", i (ex "note"), ti owlTopDataP⟩,
      ⟨.bnode "about", i (nsRdfs ++ "seeAlso"), ti owlTopDataP⟩] ++
    reification "ax" "Axiom" sub ++ reification "nested" "Annotation" note ++
    reification "about" "Axiom" about

#guard graphBodyViolations topDataAnnotations == []
#guard speciesIsDl topDataAnnotations topDataAnnotations false [] []
-- Reifying the bad assertion cannot make it legal. Only the actual
-- predicate incurs the diagnostic, not the annotatedProperty metadata.
private def badDataAssertion := trlit (ex "a") owlTopDataP "bad" (nsXsd ++ "string")
private def badDataMetadata := reification "bad" "Axiom" badDataAssertion
#guard topDataViolations (badDataAssertion :: badDataMetadata) == ["top-data-property-misused"]
#guard topDataViolations badDataMetadata == ["top-data-property-misused"]
#guard hasV (annGraph ++ [⟨.bnode "r", i owlOnPropertyP, ti owlTopDataP⟩])
  "top-data-property-misused"
#guard hasV (annGraph ++ [tr (ex "o") (ex "undeclared") owlTopDataP])
  "top-data-property-misused"
#guard hasV (annGraph ++ [tr (ex "d") rdfsDomainP owlTopDataP])
  "top-data-property-misused"
#guard hasV (annGraph ++ [tr (ex "note") rdfTypeP owlDataPropC,
  tr (ex "a") (ex "note") owlTopDataP]) "top-data-property-misused"
#guard hasV (annGraph ++ [tr (ex "note") rdfTypeP owlObjPropC,
  tr (ex "a") (ex "note") owlTopDataP]) "top-data-property-misused"

/-- `dt owl:equivalentClass _:r` with `_:r` the complement of `used`. -/
private def defines (dt r used : String) : Graph :=
  [⟨si dt, i (nsOwl ++ "equivalentClass"), .bnode r⟩,
   ⟨.bnode r, i rdfTypeP, ti (nsRdfs ++ "Datatype")⟩,
   ⟨.bnode r, i (nsOwl ++ "datatypeComplementOf"), ti used⟩]

-- Blank range nodes are not datatype declarations. A repeated
-- declaration in the same graph also contributes only one triple.
private def bareDeclaration (dt : String) : Graph := [tr dt rdfTypeP rdfsDatatypeC]
private def orphan := okGraph ++ bareDeclaration (ex "D1")
private def aliasGraph := orphan ++ defines (ex "D1") "r1" (nsXsd ++ "string")

#guard hasV orphan "datatype-without-definition"
#guard !speciesIsDl orphan orphan false [] []
#guard graphBodyViolations (orphan ++ orphan.reverse) == graphBodyViolations orphan
#guard !hasV aliasGraph "datatype-without-definition"
#guard graphBodyViolations aliasGraph == []
#guard !hasV (okGraph ++ bareDeclaration (nsXsd ++ "integer")) "datatype-without-definition"
#guard !hasV (okGraph ++ bareDeclaration (nsRdfs ++ "Literal")) "datatype-without-definition"
#guard hasV (okGraph ++ bareDeclaration (nsXsd ++ "date")) "datatype-without-definition"
#print axioms missingDefinition_iff

#guard !(hasV (dataG ++ defines (ex "D1") "r1" (ex "D2") ++ defines (ex "D2") "r2" (nsXsd ++ "string"))
  "cyclic-datatype-definition")
#guard hasV (dataG ++ defines (ex "D1") "r1" (ex "D2") ++ defines (ex "D2") "r2" (ex "D1"))
  "cyclic-datatype-definition"
#guard hasV (dataG ++ defines (ex "D1") "r1" (ex "D1")) "cyclic-datatype-definition"
#guard hasV (dataG ++ defines (ex "D1") "r1" (nsXsd ++ "string") ++ defines (ex "D1") "r2" (nsXsd ++ "integer"))
  "datatype-defined-twice"
#guard !(hasV (dataG ++ defines (ex "D1") "r1" (nsXsd ++ "string")) "datatype-defined-twice")
#guard hasV (dataG ++ defines (nsXsd ++ "integer") "r1" (nsXsd ++ "string"))
  "builtin-datatype-redefined"

/-! #### Anonymous individuals -/

private def anonG : Graph := okGraph ++ [tr (ex "x1") rdfTypeP owlClassC]

private def anonV (g : Graph) (prefix_ : String) : Bool := hasV g prefix_

#guard anonV (anonG ++ [⟨.bnode "n", i (nsOwl ++ "sameAs"), exI "a"⟩])
  "anonymous-individual-in-sameAs-or-differentFrom"
#guard anonV (anonG ++ [⟨si (ex "a"), i (nsOwl ++ "differentFrom"), .bnode "n"⟩])
  "anonymous-individual-in-sameAs-or-differentFrom"
#guard !(anonV (anonG ++ [tr (ex "a") (nsOwl ++ "sameAs") (ex "b")]) "anonymous-individual")
#guard anonV (anonG ++ restr "r1" "p" owlHasValueP (.bnode "n")) "anonymous-individual-in-ObjectHasValue"
#guard !(anonV (anonG ++ restr "r1" "p" owlHasValueP (exI "a")) "anonymous-individual")
#guard anonV (anonG ++ [⟨.bnode "c", i rdfTypeP, ti owlClassC⟩] ++
  (let (h, g) := listTriples "ol" [.bnode "n"]; ⟨.bnode "c", i owlOneOfP, h⟩ :: g))
  "anonymous-individual-in-ObjectOneOf"
#guard !(anonV (anonG ++ [⟨.bnode "c", i rdfTypeP, ti owlClassC⟩] ++
  (let (h, g) := listTriples "ol" [exI "a"]; ⟨.bnode "c", i owlOneOfP, h⟩ :: g))
  "anonymous-individual")
#guard anonV (anonG ++ [⟨.bnode "npa", i rdfTypeP, ti (nsOwl ++ "NegativePropertyAssertion")⟩,
  ⟨.bnode "npa", i owlSourceIndP, .bnode "n"⟩, ⟨.bnode "npa", i owlAssertionPropP, exI "p"⟩,
  ⟨.bnode "npa", i owlTargetIndP, exI "b"⟩]) "anonymous-individual-in-negative-assertion"
-- the anonymous individual graph is a forest ...
#guard !(anonV (anonG ++ [⟨.bnode "x", i (ex "p"), .bnode "y"⟩]) "anonymous-individual")
#guard anonV (anonG ++ [⟨.bnode "x", i (ex "p"), .bnode "y"⟩, ⟨.bnode "y", i (ex "p"), .bnode "x"⟩])
  "anonymous-individuals-not-a-forest"
-- ... and each tree has a vertex with at most one link to a named individual
#guard anonV (anonG ++ [⟨.bnode "x", i (ex "p"), exI "a"⟩, ⟨.bnode "x", i (ex "p"), exI "b"⟩])
  "anonymous-individual-tree-without-leaf"
#guard !(anonV (anonG ++ [⟨.bnode "x", i (ex "p"), exI "a"⟩]) "anonymous-individual")
#guard !(anonV (anonG ++ [⟨.bnode "x", i (ex "p"), exI "a"⟩, ⟨.bnode "x", i (ex "p"), .bnode "y"⟩,
  ⟨.bnode "y", i (ex "p"), exI "b"⟩]) "anonymous-individual")

/-! ### The functional-syntax variant skips the header check only -/

/-- A header-less graph whose BODY is clean: an assertion triple makes
    it not typing-only, so the full check rejects it and the
    functional-syntax variant accepts it. That is the whole difference
    between the two entry points, in one pair. -/
private def noHeader : Graph :=
  [ tr (ex "p") rdfTypeP owlObjPropC
  , tr (ex "C") rdfTypeP owlClassC
  , tr (ex "a") rdfTypeP (ex "C")
  , tr (ex "a") (ex "p") (ex "b")
  , tr (ex "b") rdfTypeP (ex "C") ]

#guard docHeaderViolations noHeader == ["no-ontology-header"]
#guard graphBodyViolations noHeader == []
#guard !speciesIsDl noHeader noHeader false [] []
#guard speciesIsDlFunctional noHeader false []

/-! ### The conclusion document is judged too

Two cases with the SAME premise differ when the conclusion does — the
reason `speciesIsDl` takes five arguments. -/

#guard speciesIsDl okGraph okGraph true okGraph okGraph
#guard !speciesIsDl okGraph okGraph true
         [tr (ex "a") (ex "undeclared") (ex "b")]
         (okGraph ++ [tr (ex "a") (ex "undeclared") (ex "b")])

end Checks


/-! ## The species check with indexes (https://github.com/danbri/factoidal/issues/766)

The definitions above are the specification. They read the graph with list
scans: `hasTripleSp`, `findObjectSp` and `countSp` scan every triple for one
(subject, predicate) pair, `DeclIndex` membership scans a list of keys, and
the anonymous-individual check counts the named links of each blank node with
one scan of the graph per node. On QUDT 3.4.0 (130,404 triples, 4,860 blank
nodes in object property assertions) the check took 241 s, 225 s of it in the
named-link counts, and the time grew 34 times from 32,000 to 65,000 lines.

The twins below compute the same lists with three indexes built once per
graph: `spIndexOf` (subject key and predicate to the objects, in graph
order), `DeclSets` (the `DeclIndex` lists as hash sets) and `namedLinkCounts`
(the named-link count of every key). Each twin is proved equal to its
specification; `@[csimp]` theorems at the end make the compiler emit the
twins wherever the source calls `graphBodyViolations`, `speciesViolations`,
`speciesIsDl`, `speciesViolationsFunctional` or `speciesIsDlFunctional`. -/

/-! ### Subject-predicate index -/

/-- Objects of each (subject key, predicate IRI) pair, in graph order. -/
abbrev SpIndex := Std.HashMap (String × String) (List Term)

def spIndexOf (g : Graph) : SpIndex :=
  g.foldr (fun t m =>
    m.insert (subjKey t.s, t.p.val) (t.o :: m.getD (subjKey t.s, t.p.val) [])) ∅

/-- The (subject key, predicate) selector the scans use. -/
def spSel (sk p : String) (t : Triple) : Bool := t.p.val == p && subjKey t.s == sk

theorem spIndexOf_getD (g : Graph) (sk p : String) :
    (spIndexOf g).getD (sk, p) [] = (g.filter (spSel sk p)).map (·.o) := by
  induction g with
  | nil => simp [spIndexOf]
  | cons t rest ih =>
      unfold spIndexOf at ih ⊢
      rw [List.foldr_cons, Std.HashMap.getD_insert, List.filter_cons]
      by_cases h : spSel sk p t = true
      · have hk : (subjKey t.s, t.p.val) = (sk, p) := by
          simp only [spSel, Bool.and_eq_true, beq_iff_eq] at h
          rw [h.1, h.2]
        rw [hk, ih]
        simp [h]
      · have hk : ((subjKey t.s, t.p.val) == (sk, p)) = false := by
          simp only [spSel, Bool.and_eq_true, beq_iff_eq, not_and] at h
          simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
          intro h1 h2
          exact h h2 h1
        rw [hk, ih]
        simp [h]

def hasTripleSpI (ix : SpIndex) (sk p : String) : Bool := !(ix.getD (sk, p) []).isEmpty

def findObjectSpI (ix : SpIndex) (sk p : String) : Option Term := (ix.getD (sk, p) []).head?

def countSpI (ix : SpIndex) (sk p : String) : Nat := (ix.getD (sk, p) []).length

def hasTypeSpI (ix : SpIndex) (sk ty : String) : Bool :=
  (ix.getD (sk, rdfTypeP) []).any (fun o => termIsIri o ty)

private theorem any_eq_not_isEmpty_filter (l : List Triple) (f : Triple → Bool) :
    l.any f = !(l.filter f).isEmpty := by
  induction l with
  | nil => rfl
  | cons t rest ih => by_cases h : f t = true <;> simp [h, ih]

theorem hasTripleSpI_eq (g : Graph) (sk p : String) :
    hasTripleSpI (spIndexOf g) sk p = hasTripleSp g sk p := by
  unfold hasTripleSpI hasTripleSp
  rw [spIndexOf_getD, any_eq_not_isEmpty_filter, List.isEmpty_map]
  rfl

theorem findObjectSpI_eq (g : Graph) (sk p : String) :
    findObjectSpI (spIndexOf g) sk p = findObjectSp g sk p := by
  unfold findObjectSpI findObjectSp
  rw [spIndexOf_getD, List.head?_map, List.head?_filter]
  rfl

theorem countSpI_eq (g : Graph) (sk p : String) :
    countSpI (spIndexOf g) sk p = countSp g sk p := by
  unfold countSpI countSp
  rw [spIndexOf_getD, List.length_map]
  rfl

theorem hasTypeSpI_eq (g : Graph) (sk ty : String) :
    hasTypeSpI (spIndexOf g) sk ty = hasTypeSp g sk ty := by
  unfold hasTypeSpI hasTypeSp
  rw [spIndexOf_getD]
  induction g with
  | nil => rfl
  | cons t rest ih =>
      by_cases h : spSel sk rdfTypeP t = true
      · simp only [spSel, Bool.and_eq_true, beq_iff_eq] at h
        simp [spSel, h, ih]
      · simp only [spSel, Bool.and_eq_true, beq_iff_eq, not_and] at h
        by_cases h1 : t.p.val = rdfTypeP
        · have h2 := h h1
          simp [spSel, h1, h2, ih]
        · simp [spSel, h1, ih]

/-! ### Declaration sets -/

structure DeclSets where
  cls      : Std.HashSet String
  restr    : Std.HashSet String
  datatype : Std.HashSet String
  objProp  : Std.HashSet String
  dataProp : Std.HashSet String
  annProp  : Std.HashSet String
  charProp : Std.HashSet String
  hasDR    : Std.HashSet String
  inv      : Std.HashSet String
  annSubj  : Std.HashSet String

def DeclIndex.sets (d : DeclIndex) : DeclSets :=
  { cls := .ofList d.cls, restr := .ofList d.restr, datatype := .ofList d.datatype
  , objProp := .ofList d.objProp, dataProp := .ofList d.dataProp
  , annProp := .ofList d.annProp, charProp := .ofList d.charProp
  , hasDR := .ofList d.hasDR, inv := .ofList d.inv, annSubj := .ofList d.annSubj }

theorem setContains (l : List String) (k : String) :
    (Std.HashSet.ofList l).contains k = l.contains k := Std.HashSet.contains_ofList

def propEvidenceS (s : DeclSets) (k : String) : Bool :=
  s.objProp.contains k || s.dataProp.contains k || s.annProp.contains k ||
  s.inv.contains k ||
  (s.charProp.contains k && (s.hasDR.contains k || s.inv.contains k))

theorem propEvidenceS_eq (d : DeclIndex) (k : String) :
    propEvidenceS d.sets k = propEvidence d k := by
  simp [propEvidenceS, propEvidence, DeclIndex.sets]

def classEvidenceI (ix : SpIndex) (s : DeclSets) (k : String) : Bool :=
  s.cls.contains k || s.datatype.contains k || s.restr.contains k ||
  hasTripleSpI ix k owlIntersectionOfP || hasTripleSpI ix k owlUnionOfP ||
  hasTripleSpI ix k owlComplementOfP || hasTripleSpI ix k owlOneOfP ||
  hasTripleSpI ix k owlOnPropertyP

theorem classEvidenceI_eq (g : Graph) (d : DeclIndex) (k : String) :
    classEvidenceI (spIndexOf g) d.sets k = classEvidence g d k := by
  simp [classEvidenceI, classEvidence, DeclIndex.sets, hasTripleSpI_eq]

def datatypeEvidenceI (ix : SpIndex) (s : DeclSets) (dt : String) : Bool :=
  builtinDatatypes.contains dt ||
  s.cls.contains ("I" ++ dt) ||
  hasTripleSpI ix ("I" ++ dt) owlEquivClassP ||
  hasTripleSpI ix ("I" ++ dt) owlOnDatatypeP ||
  hasTripleSpI ix ("I" ++ dt) owlOneOfP

theorem datatypeEvidenceI_eq (g : Graph) (d : DeclIndex) (dt : String) :
    datatypeEvidenceI (spIndexOf g) d.sets dt = datatypeEvidence g d dt := by
  simp [datatypeEvidenceI, datatypeEvidence, DeclIndex.sets, hasTripleSpI_eq]

/-- `collectionMembers` with the index, as a loop: the members so far are
kept in reverse in `acc`, so a long RDF list costs no stack. -/
def collectionMembersLoop (ix : SpIndex) : Term → Nat → List Term → List Term
  | _, 0, acc => acc.reverse
  | node, f + 1, acc =>
      match termKeyDl node with
      | none => acc.reverse
      | some nk =>
          if termIsIri node rdfNilI then acc.reverse
          else match findObjectSpI ix nk rdfFirstP with
               | none => acc.reverse
               | some first =>
                   match findObjectSpI ix nk rdfRestP with
                   | none => (first :: acc).reverse
                   | some rest => collectionMembersLoop ix rest f (first :: acc)

def collectionMembersI (ix : SpIndex) (node : Term) (fuel : Nat) : List Term :=
  collectionMembersLoop ix node fuel []

private theorem collectionMembersLoop_eq (g : Graph) (node : Term) (fuel : Nat)
    (acc : List Term) :
    collectionMembersLoop (spIndexOf g) node fuel acc
      = acc.reverse ++ collectionMembers g node fuel := by
  induction fuel generalizing node acc with
  | zero => simp [collectionMembersLoop, collectionMembers]
  | succ f ih =>
      unfold collectionMembersLoop collectionMembers
      cases termKeyDl node with
      | none => simp
      | some nk =>
          simp only [findObjectSpI_eq]
          cases findObjectSp g nk rdfFirstP <;> cases findObjectSp g nk rdfRestP <;>
            by_cases hn : termIsIri node rdfNilI = true <;> simp [ih, hn]

theorem collectionMembersI_eq (g : Graph) (node : Term) (fuel : Nat) :
    collectionMembersI (spIndexOf g) node fuel = collectionMembers g node fuel := by
  unfold collectionMembersI
  rw [collectionMembersLoop_eq]
  simp

/-! ### Duplicate removal -/

/-- `dedupStrs` with a hash set: the last occurrence of each string, in
order. -/
def dedupStrsFast (l : List String) : List String :=
  (l.foldr (fun x (acc : Std.HashSet String × List String) =>
    if acc.1.contains x then acc else (acc.1.insert x, x :: acc.2)) (∅, [])).2

private theorem dedupFold (l : List String) :
    (∀ y, (l.foldr (fun x (acc : Std.HashSet String × List String) =>
      if acc.1.contains x then acc else (acc.1.insert x, x :: acc.2)) (∅, [])).1.contains y
        = l.contains y) ∧
    (l.foldr (fun x (acc : Std.HashSet String × List String) =>
      if acc.1.contains x then acc else (acc.1.insert x, x :: acc.2)) (∅, [])).2
        = dedupStrs l := by
  induction l with
  | nil => exact ⟨fun y => by simp, rfl⟩
  | cons x rest ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [List.foldr_cons]
      by_cases hx : rest.contains x = true
      · have hc : (rest.foldr (fun x (acc : Std.HashSet String × List String) =>
            if acc.1.contains x then acc else (acc.1.insert x, x :: acc.2)) (∅, [])).1.contains x
              = true := by rw [h1]; exact hx
        simp only [hc, if_true]
        refine ⟨fun y => ?_, ?_⟩
        · rw [h1, List.contains_cons]
          by_cases hy : y = x
          · subst hy; rw [hx]; simp
          · simp [hy]
        · rw [h2, dedupStrs.eq_2, if_pos hx]
      · have hc : (rest.foldr (fun x (acc : Std.HashSet String × List String) =>
            if acc.1.contains x then acc else (acc.1.insert x, x :: acc.2)) (∅, [])).1.contains x
              = false := by rw [h1]; simpa using hx
        simp only [hc, Bool.false_eq_true, if_false]
        refine ⟨fun y => ?_, ?_⟩
        · rw [Std.HashSet.contains_insert, h1, List.contains_cons]
          by_cases hy : y = x
          · subst hy; simp
          · have : (x == y) = false := by simp; exact fun h => hy h.symm
            simp [this, hy]
        · rw [h2, dedupStrs.eq_2, if_neg hx]

theorem dedupStrsFast_eq (l : List String) : dedupStrsFast l = dedupStrs l :=
  (dedupFold l).2

/-! ### Named links of the anonymous individual graph -/

/-- One or two optional keys as a list without repeats. -/
def keysOf : Option String → Option String → List String
  | some a, some b => if a == b then [a] else [a, b]
  | some a, none => [a]
  | none, some b => [b]
  | none, none => []

theorem keysOf_count (k1 k2 : Option String) (k : String) :
    (keysOf k1 k2).count k = if (k1 == some k || k2 == some k) then 1 else 0 := by
  cases k1 <;> cases k2 <;> simp only [keysOf, List.count_cons, List.count_nil]
  · simp
  · rename_i b; by_cases h : b = k <;> simp [h]
  · rename_i a; by_cases h : a = k <;> simp [h]
  · rename_i a b
    by_cases hab : a = b
    · subst hab; by_cases h : a = k <;> simp [h]
    · have hab' : (a == b) = false := by simpa using hab
      rw [if_neg (by simp [hab'])]
      simp only [List.count_cons, List.count_nil]
      by_cases ha : a = k <;> by_cases hb : b = k <;> simp_all

/-- The keys whose named-link count the triple `t` raises by one (the
selector of `anonymousIndividualViolations`' `namedLinks`): its subject when
the object is an IRI, its object when the subject is an IRI, each once. -/
def linkKeys (t : Triple) : List String :=
  keysOf (match t.o with | .iri _ => some (subjKey t.s) | _ => none)
    (match t.s with | .iri _ => termKeyDl t.o | _ => none)

/-- The selector of `namedLinks k`, without the assertion test. -/
def linkSel (k : String) (t : Triple) : Bool :=
  (subjKey t.s == k && (match t.o with | .iri _ => true | _ => false)) ||
  (termKeyDl t.o == some k && (match t.s with | .iri _ => true | _ => false))

theorem linkKeys_count (t : Triple) (k : String) :
    (linkKeys t).count k = if linkSel k t then 1 else 0 := by
  unfold linkKeys
  rw [keysOf_count]
  congr 1
  unfold linkSel
  cases t.s <;> cases t.o <;> simp

def bumpKey (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

private theorem bumpKeys_getD (ks : List String) (m : Std.HashMap String Nat) (k : String) :
    (ks.foldl bumpKey m).getD k 0 = m.getD k 0 + ks.count k := by
  induction ks generalizing m with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, ih, List.count_cons]
      unfold bumpKey
      rw [Std.HashMap.getD_insert]
      by_cases h : a = k
      · subst h; simp; omega
      · have : (a == k) = false := by simpa using h
        simp [this]

/-- Each key's number of named links among the triples that pass `a`. -/
def namedLinkCounts (a : Triple → Bool) (g : Graph) : Std.HashMap String Nat :=
  g.foldl (fun m t => if a t then (linkKeys t).foldl bumpKey m else m) ∅

private theorem namedLinkCounts_fold (a : Triple → Bool) (g : Graph)
    (m : Std.HashMap String Nat) (k : String) :
    (g.foldl (fun m t => if a t then (linkKeys t).foldl bumpKey m else m) m).getD k 0
      = m.getD k 0 + (g.filter (fun t => a t && linkSel k t)).length := by
  induction g generalizing m with
  | nil => simp
  | cons t rest ih =>
      rw [List.foldl_cons, ih, List.filter_cons]
      by_cases ha : a t = true
      · simp only [ha, if_true, bumpKeys_getD, linkKeys_count, Bool.true_and]
        by_cases hl : linkSel k t = true
        · simp [hl]; omega
        · simp [hl]
      · simp [ha]

theorem namedLinkCounts_getD (a : Triple → Bool) (g : Graph) (k : String) :
    (namedLinkCounts a g).getD k 0 = (g.filter (fun t => a t && linkSel k t)).length := by
  unfold namedLinkCounts
  rw [namedLinkCounts_fold]
  simp

/-! ### Table 5 -/

def table5RedundantI (ix : SpIndex) (t : Triple) : Bool :=
  if t.p.val != rdfTypeP then false
  else match t.o with
  | .iri o =>
      let sk := subjKey t.s
      if o.val == rdfsClassC then
        hasTypeSpI ix sk owlClassC || hasTypeSpI ix sk rdfsDatatypeC ||
        hasTypeSpI ix sk owlDataRangeC || hasTypeSpI ix sk owlRestrictionC
      else if o.val == owlClassC then hasTypeSpI ix sk owlRestrictionC
      else if o.val == rdfPropertyC then propertyTypings.any (hasTypeSpI ix sk)
      else if o.val == rdfListC then
        hasTripleSpI ix sk rdfFirstP && hasTripleSpI ix sk rdfRestP
      else false
  | _ => false

theorem table5RedundantI_eq (g : Graph) (t : Triple) :
    table5RedundantI (spIndexOf g) t = table5Redundant g t := by
  unfold table5RedundantI table5Redundant
  have hty : hasTypeSpI (spIndexOf g) = hasTypeSp g := by
    funext sk ty; exact hasTypeSpI_eq g sk ty
  simp only [hty, hasTripleSpI_eq] <;> rfl

def dropTable5RedundantI (g : Graph) : Graph :=
  let ix := spIndexOf g
  g.filter (fun t => !table5RedundantI ix t)

theorem dropTable5RedundantI_eq (g : Graph) : dropTable5RedundantI g = dropTable5Redundant g := by
  simp only [dropTable5RedundantI, dropTable5Redundant, table5RedundantI_eq]

/-! ### Per-triple checks -/

def tripleViolationsI (g : Graph) (ix : SpIndex) (s : DeclSets) (t : Triple) : List String :=
  let v1 :=
    match t.s with
    | .iri i =>
        if iriReserved i.val && !(subjectWhitelist.contains i.val)
        then ["reserved-vocabulary-subject: " ++ i.val] else []
    | _ => []
  let v2 :=
    if iriReserved t.p.val then []
    else if builtinAnnProps.contains t.p.val || builtinProps.contains t.p.val then []
    else if propEvidenceS s ("I" ++ t.p.val) then []
    else if s.annSubj.contains (subjKey t.s) then []
    else ["untyped-predicate: " ++ t.p.val]
  let v3 :=
    if t.p.val != rdfTypeP then []
    else match t.o with
    | .literal _ => ["literal-as-type-object"]
    | .tripleTerm _ _ _ => ["triple-term-as-type-object"]
    | .bnode b =>
        if classEvidenceI ix s ("B" ++ b) then [] else ["undefined-bnode-class-expression"]
    | .iri o =>
        if iriReserved o.val then
          (if typeObjectWhitelist.contains o.val then []
           else ["reserved-vocabulary-as-class: " ++ o.val])
        else if classEvidenceI ix s ("I" ++ o.val) then []
        else ["untyped-class: " ++ o.val]
  let v4 :=
    if t.p.val != owlOnPropertyP then []
    else match t.o with
    | .literal _ => ["literal-as-onProperty"]
    | .tripleTerm _ _ _ => ["triple-term-as-onProperty"]
    | .bnode b => if s.inv.contains ("B" ++ b) then [] else ["undefined-bnode-onProperty"]
    | .iri o =>
        if builtinProps.contains o.val then []
        else if iriReserved o.val then ["reserved-vocabulary-as-onProperty: " ++ o.val]
        else if propEvidenceS s ("I" ++ o.val) then []
        else ["untyped-onProperty: " ++ o.val]
  let v5 :=
    match t.o with
    | .literal _ =>
        if s.objProp.contains ("I" ++ t.p.val)
        then ["object-property-with-literal-object: " ++ t.p.val] else []
    | _ => []
  let v6 :=
    match t.o with
    | .literal l =>
        let dt := l.val.datatype.val
        if datatypeEvidenceI ix s dt then []
        else if iriReserved dt then ["reserved-vocabulary-as-datatype: " ++ dt]
        else ["undefined-datatype: " ++ dt]
    | _ => []
  let v7 :=
    if (t.p.val == rdfsRangeP && s.dataProp.contains (subjKey t.s))
       || t.p.val == owlOnDatatypeP then
      match t.o with
      | .iri o =>
          if datatypeEvidenceI ix s o.val then []
          else if iriReserved o.val then ["reserved-vocabulary-as-datatype: " ++ o.val]
          else ["undefined-datatype: " ++ o.val]
      | _ => []
    else []
  let v8 :=
    if t.p.val == rdfFirstP || t.p.val == rdfRestP then
      let sk := subjKey t.s
      if countSpI ix sk rdfFirstP == 1 && countSpI ix sk rdfRestP == 1 then []
      else ["malformed-rdf-list-node"]
    else []
  let v9 :=
    if t.p.val == owlChainP then
      interiorSelfViolations (subjKey t.s) (collectionMembersI ix t.o g.length)
    else []
  v1 ++ v2 ++ v3 ++ v4 ++ v5 ++ v6 ++ v7 ++ v8 ++ v9

theorem tripleViolationsI_eq (g : Graph) (d : DeclIndex) (t : Triple) :
    tripleViolationsI g (spIndexOf g) d.sets t = tripleViolations g d t := by
  have hp : propEvidenceS d.sets = propEvidence d := funext (propEvidenceS_eq d)
  have hc : classEvidenceI (spIndexOf g) d.sets = classEvidence g d :=
    funext (classEvidenceI_eq g d)
  have hd : datatypeEvidenceI (spIndexOf g) d.sets = datatypeEvidence g d :=
    funext (datatypeEvidenceI_eq g d)
  have hn : countSpI (spIndexOf g) = countSp g := by
    funext sk p; exact countSpI_eq g sk p
  have hm : collectionMembersI (spIndexOf g) = collectionMembers g := by
    funext n f; exact collectionMembersI_eq g n f
  unfold tripleViolationsI tripleViolations
  rw [hp, hc, hd, hn, hm]
  simp only [DeclIndex.sets, setContains] <;> rfl

/-! ### Punning -/

def punningHereS (s : DeclSets) (k : String) : List String :=
  if !(k.startsWith "I") then []
  else
    (if s.cls.contains k && s.datatype.contains k
     then ["illegal-punning-class-datatype: " ++ k] else []) ++
    (if s.objProp.contains k && s.dataProp.contains k
     then ["illegal-punning-object-data-property: " ++ k] else []) ++
    (if s.objProp.contains k && s.annProp.contains k
     then ["illegal-punning-object-annotation-property: " ++ k] else []) ++
    (if s.dataProp.contains k && s.annProp.contains k
     then ["illegal-punning-data-annotation-property: " ++ k] else [])

def punningViolationsS (d : DeclIndex) (s : DeclSets) : List String :=
  (dedupStrsFast (d.cls ++ d.objProp ++ d.dataProp)).flatMap (punningHereS s)

private theorem punningKeys_flatMap (d : DeclIndex) (ks : List String) :
    punningViolationsKeys d ks = ks.flatMap (punningHereS d.sets) := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
      rw [punningViolationsKeys, List.flatMap_cons, ih]
      simp only [punningHereS, DeclIndex.sets, setContains]

theorem punningViolationsS_eq (d : DeclIndex) :
    punningViolationsS d d.sets = punningViolations d := by
  unfold punningViolationsS punningViolations
  rw [dedupStrsFast_eq, punningKeys_flatMap]

/-! ### Simple roles -/

def opeOfTermI (ix : SpIndex) (t : Term) : Option Ope :=
  match t with
  | .iri i => some ⟨"I" ++ i.val, false⟩
  | .bnode b =>
      match findObjectSpI ix ("B" ++ b) owlInverseOfP with
      | some (.iri p) => some ⟨"I" ++ p.val, true⟩
      | _ => none
  | _ => none

theorem opeOfTermI_eq (g : Graph) (t : Term) : opeOfTermI (spIndexOf g) t = opeOfTerm g t := by
  unfold opeOfTermI opeOfTerm
  simp only [findObjectSpI_eq] <;> rfl

def opeOfSubjectI (ix : SpIndex) (s : Subject) : Option Ope :=
  opeOfTermI ix (subjTermDl s)

theorem opeOfSubjectI_eq (g : Graph) : opeOfSubjectI (spIndexOf g) = opeOfSubject g :=
  funext fun s => opeOfTermI_eq g (subjTermDl s)

def simpleRoleViolationsI (g : Graph) (ix : SpIndex) (ns : List String) : List String :=
  let keyOfTerm := fun (t : Term) => (opeOfTermI ix t).map (·.key)
  let restrictions := (dedupStrsFast (subjectsOfP g owlOnPropertyP)).flatMap (fun r =>
    if cardinalityPreds.any (fun cp => hasTripleSpI ix r cp) || hasTripleSpI ix r owlHasSelfP then
      match (findObjectSpI ix r owlOnPropertyP).bind keyOfTerm with
      | some k => if ns.contains k then ["non-simple-property-in-restriction: " ++ k] else []
      | none => []
    else [])
  let characteristics := characteristicViolations g (opeOfSubjectI ix) ns
  let disjoint := g.flatMap (fun t =>
    if t.p.val == owlPropDisjointP then
      [opeOfSubjectI ix t.s, opeOfTermI ix t.o].flatMap (fun o? =>
        match o? with
        | some o => if ns.contains o.key then ["non-simple-property-in-disjointness: " ++ o.key] else []
        | none => [])
    else [])
  let allDisjoint := (subjectsTyped g (nsOwl ++ "AllDisjointProperties")).flatMap (fun n =>
    match findObjectSpI ix n owlMembersP with
    | some l =>
        (collectionMembersI ix l g.length).flatMap (fun m =>
          match keyOfTerm m with
          | some k => if ns.contains k then ["non-simple-property-in-disjointness: " ++ k] else []
          | none => [])
    | none => [])
  restrictions ++ characteristics ++ disjoint ++ allDisjoint

theorem simpleRoleViolationsI_eq (g : Graph) (ns : List String) :
    simpleRoleViolationsI g (spIndexOf g) ns = simpleRoleViolations g ns := by
  have ho : opeOfTermI (spIndexOf g) = opeOfTerm g := funext (opeOfTermI_eq g)
  have hh : hasTripleSpI (spIndexOf g) = hasTripleSp g := by
    funext sk p; exact hasTripleSpI_eq g sk p
  have hf : findObjectSpI (spIndexOf g) = findObjectSp g := by
    funext sk p; exact findObjectSpI_eq g sk p
  have hm : collectionMembersI (spIndexOf g) = collectionMembers g := by
    funext n f; exact collectionMembersI_eq g n f
  unfold simpleRoleViolationsI simpleRoleViolations
  simp only [ho, hh, hf, hm, dedupStrsFast_eq, opeOfSubjectI_eq] <;> rfl

/-! ### Anonymous individuals -/

private theorem any_contains_flatten (comps : List (List String)) (v : String) :
    comps.any (fun c => c.contains v) = comps.flatten.contains v := by
  induction comps with
  | nil => rfl
  | cons c rest ih => rw [List.any_cons, List.flatten_cons, List.contains_append, ih]

def anonymousIndividualViolationsI (g : Graph) (ix : SpIndex) (s : DeclSets) : List String :=
  let sameDiff := g.filterMap (fun t =>
    if (t.p.val == owlSameAsP || t.p.val == owlDifferentFromP) &&
       (isBnodeSubject t.s || isBnodeTerm t.o)
    then some "anonymous-individual-in-sameAs-or-differentFrom" else none)
  let allDifferent := (subjectsTyped g (nsOwl ++ "AllDifferent")).flatMap (fun n =>
    [owlMembersP, owlDistinctMembersP].flatMap (fun p =>
      match findObjectSpI ix n p with
      | some l =>
          if (collectionMembersI ix l g.length).any isBnodeTerm
          then ["anonymous-individual-in-AllDifferent"] else []
      | none => []))
  let negative := (subjectsTyped g (nsOwl ++ "NegativePropertyAssertion")).flatMap (fun n =>
    [owlSourceIndP, owlTargetIndP].flatMap (fun p =>
      match findObjectSpI ix n p with
      | some (.bnode _) => ["anonymous-individual-in-negative-assertion"]
      | _ => []))
  let oneOf := g.filterMap (fun t =>
    if t.p.val == owlOneOfP && !(s.datatype.contains (subjKey t.s)) &&
       (collectionMembersI ix t.o g.length).any isBnodeTerm
    then some "anonymous-individual-in-ObjectOneOf" else none)
  let hasValue := g.filterMap (fun t =>
    if t.p.val == owlHasValueP && isBnodeTerm t.o
    then some "anonymous-individual-in-ObjectHasValue" else none)
  let assertion := fun (t : Triple) => s.objProp.contains ("I" ++ t.p.val)
  let edges : List (String × String) := g.filterMap (fun t =>
    match t.s, t.o with
    | .bnode a, .bnode b => if assertion t then some ("B" ++ a, "B" ++ b) else none
    | _, _ => none)
  let counts := namedLinkCounts assertion g
  let verts : List String := dedupStrsFast (g.flatMap (fun t =>
    if assertion t then
      (match t.s with | .bnode b => ["B" ++ b] | _ => []) ++
      (match t.o with | .bnode b => ["B" ++ b] | _ => [])
    else []))
  let forest :=
    match componentsOf edges with
    | none => ["anonymous-individuals-not-a-forest"]
    | some comps =>
        let inComps : Std.HashSet String := .ofList comps.flatten
        let isolated := verts.filter (fun v => !(inComps.contains v))
        (comps ++ isolated.map (fun v => [v])).filterMap (fun c =>
          if c.any (fun v => counts.getD v 0 ≤ 1) then none
          else some "anonymous-individual-tree-without-leaf")
  sameDiff ++ allDifferent ++ negative ++ oneOf ++ hasValue ++ forest

theorem anonymousIndividualViolationsI_eq (g : Graph) (d : DeclIndex) :
    anonymousIndividualViolationsI g (spIndexOf g) d.sets = anonymousIndividualViolations g d := by
  have hf : findObjectSpI (spIndexOf g) = findObjectSp g := by
    funext sk p; exact findObjectSpI_eq g sk p
  have hm : collectionMembersI (spIndexOf g) = collectionMembers g := by
    funext n f; exact collectionMembersI_eq g n f
  have hc : ∀ (a : Triple → Bool) (k : String),
      (namedLinkCounts a g).getD k 0 = (g.filter (fun t => a t && linkSel k t)).length :=
    fun a k => namedLinkCounts_getD a g k
  unfold anonymousIndividualViolationsI anonymousIndividualViolations
  simp only [hf, hm, hc, dedupStrsFast_eq, DeclIndex.sets, setContains, linkSel,
    any_contains_flatten] <;> rfl

/-! ### The body, and the species verdict -/

def globalRestrictionViolationsI (g : Graph) (ix : SpIndex) (d : DeclIndex) (s : DeclSets) :
    List String :=
  let ns := nonsimpleKeys g
  topDataIssues g d ++ datatypeDefinitionViolations g d ++
  simpleRoleViolationsI g ix ns ++ regularityViolations g ++
  anonymousIndividualViolationsI g ix s

theorem globalRestrictionViolationsI_eq (g : Graph) (d : DeclIndex) :
    globalRestrictionViolationsI g (spIndexOf g) d d.sets = globalRestrictionViolations g d := by
  unfold globalRestrictionViolationsI globalRestrictionViolations
  simp only [simpleRoleViolationsI_eq, anonymousIndividualViolationsI_eq]

/-- `graphBodyViolations` with the indexes. -/
private def bodyI (g0 : Graph) : List String :=
  let g := dropTable5RedundantI g0
  let d := buildDeclIndex g
  let s := d.sets
  let ix := spIndexOf g
  let perTriple := g.flatMap (tripleViolationsI g ix s)
  perTriple ++ punningViolationsS d s ++ globalRestrictionViolationsI g ix d s

private theorem bodyI_eq (g0 : Graph) : bodyI g0 = body g0 := by
  unfold bodyI body
  rw [dropTable5RedundantI_eq]
  have ht : tripleViolationsI (dropTable5Redundant g0) (spIndexOf (dropTable5Redundant g0))
      (buildDeclIndex (dropTable5Redundant g0)).sets
      = tripleViolations (dropTable5Redundant g0) (buildDeclIndex (dropTable5Redundant g0)) :=
    funext (tripleViolationsI_eq _ _)
  simp only [ht, punningViolationsS_eq, globalRestrictionViolationsI_eq]

def graphBodyViolationsI (g : Graph) : List String := checkBody bodyI (documentRows g)

theorem graphBodyViolationsI_eq (g : Graph) : graphBodyViolationsI g = graphBodyViolations g := by
  unfold graphBodyViolationsI graphBodyViolations
  rw [funext bodyI_eq]

/-! ### The twins agree with the specification on the fixtures above

`graphBodyViolationsI_eq` proves it for every graph; these cases also check
that the anonymous-individual counts see a leaf, a tree without a leaf and a
cycle (Structural Specification §11.2), so a twin that answered `[]` for
everything would fail the build. They come before the `csimp` theorems
below, which would make a later comparison call the twin twice. -/

section Checks

private def bn (b : String) : Subject := .bnode b
private def anonBase : Graph :=
  okGraph ++ [tr (ex "q") rdfTypeP owlObjPropC]

-- `_:x` has one named link: a leaf, no violation.
private def anonLeaf : Graph := anonBase ++ [trb (ex "a") (ex "p") "x"]
-- `_:x` has two named links and no other vertex: a tree without a leaf.
private def anonNoLeaf : Graph :=
  anonBase ++ [trb (ex "a") (ex "p") "x", ⟨bn "x", i (ex "q"), ti (ex "b")⟩]
-- `_:x p _:y`, `_:y q _:x`: a cycle.
private def anonCycle : Graph :=
  anonBase ++ [⟨bn "x", i (ex "p"), .bnode "y"⟩, ⟨bn "y", i (ex "q"), .bnode "x"⟩]

-- RDF Concepts §3. Repetition adds no new first value or named link.
-- Distinct values and distinct links remain violations.
#guard graphBodyViolations (listOk.reverse ++ listOk) == graphBodyViolations listOk
#guard (graphBodyViolations (listBad ++ listOk)).contains "malformed-rdf-list-node"
#guard graphBodyViolations (anonLeaf ++ anonLeaf) == graphBodyViolations anonLeaf
#guard (graphBodyViolationsI (anonNoLeaf.reverse ++ anonLeaf)).contains
  "anonymous-individual-tree-without-leaf"
#guard speciesViolations (okGraph ++ okGraph) okGraph.reverse true anonLeaf
  (anonLeaf ++ okGraph) == speciesViolations okGraph okGraph true anonLeaf anonLeaf
#guard speciesIsDlFunctional (anonLeaf.reverse ++ anonLeaf) false []
private def tripleTermGraph : Graph :=
  okGraph ++ [⟨si (ex "a"), i (ex "p"), .tripleTerm (si (ex "a")) (i (ex "p")) (ti (ex "b"))⟩]
#guard graphBodyViolations tripleTermGraph == ["rdf12-term-in-owl2-document"]
#guard !speciesIsDlFunctional tripleTermGraph false []
#guard !speciesIsDl tripleTermGraph tripleTermGraph false [] []

#guard graphBodyViolationsI orphan == graphBodyViolations orphan
#guard graphBodyViolationsI aliasGraph == []
#guard graphBodyViolationsI okGraph == graphBodyViolations okGraph
#guard graphBodyViolationsI okGraph == []
#guard graphBodyViolationsI topInterior == []
#guard graphBodyViolationsI (topInterior.reverse ++ topInterior) == []
#guard graphBodyViolationsI ordinaryInterior == graphBodyViolations ordinaryInterior
#guard graphBodyViolationsI (badInverseFunctional.reverse ++ badInverseFunctional) == qError
#guard graphBodyViolationsI badInverseTransitive == qError
#guard graphBodyViolationsI inverseFunctionalQ == []
#guard graphBodyViolationsI (inverseChain ++ [qFunctional]) == qError
#guard graphBodyViolationsI (topDataAnnotations.reverse ++ topDataAnnotations) == []
#guard graphBodyViolationsI (annGraph ++ badDataAssertion :: badDataMetadata) ==
  ["top-data-property-misused"]
#guard graphBodyViolationsI anonLeaf == graphBodyViolations anonLeaf
#guard !(graphBodyViolationsI anonLeaf).contains "anonymous-individual-tree-without-leaf"
#guard graphBodyViolationsI anonNoLeaf == graphBodyViolations anonNoLeaf
#guard (graphBodyViolationsI anonNoLeaf).contains "anonymous-individual-tree-without-leaf"
#guard graphBodyViolationsI anonCycle == graphBodyViolations anonCycle
#guard (graphBodyViolationsI anonCycle).contains "anonymous-individuals-not-a-forest"
#guard graphBodyViolationsI noHeader == graphBodyViolations noHeader
#guard graphBodyViolationsI (okGraph ++ [tr (ex "a") (ex "q") (ex "b")])
         == graphBodyViolations (okGraph ++ [tr (ex "a") (ex "q") (ex "b")])
#guard (graphBodyViolationsI (okGraph ++ [tr (ex "a") (ex "q") (ex "b")])).any
         (fun v => v.startsWith "untyped-predicate")
#guard dedupStrsFast ["a", "b", "a", "c", "b"] == dedupStrs ["a", "b", "a", "c", "b"]
#guard dedupStrsFast ["a", "b", "a", "c", "b"] == ["a", "c", "b"]

end Checks

/-! ### The compiler emits the twins -/

def speciesViolationsFast (pDoc pMerged : Graph) (hasConclusion : Bool)
    (cDoc uMerged : Graph) (available : Option (List String) := none) : List String :=
  speciesIssues bodyI pDoc pMerged hasConclusion cDoc uMerged available

theorem speciesViolations_eq_fast : @speciesViolations = @speciesViolationsFast := by
  funext pDoc pMerged hc cDoc uMerged av
  simp only [speciesViolations, speciesViolationsFast, funext bodyI_eq]

def speciesIsDlFast (pDoc pMerged : Graph) (hasConclusion : Bool)
    (cDoc uMerged : Graph) (available : Option (List String) := none) : Bool :=
  (speciesViolationsFast pDoc pMerged hasConclusion cDoc uMerged available).isEmpty

def speciesViolationsFunctionalFast (p : Graph) (hasConclusion : Bool) (u : Graph) :
    List String :=
  (graphBodyViolationsI p).map (fun v => "premise: " ++ v) ++
  (if hasConclusion then (graphBodyViolationsI u).map (fun v => "conclusion: " ++ v)
   else [])

def speciesIsDlFunctionalFast (p : Graph) (hasConclusion : Bool) (u : Graph) : Bool :=
  (speciesViolationsFunctionalFast p hasConclusion u).isEmpty

@[csimp] theorem graphBodyViolations_eq_fast : @graphBodyViolations = @graphBodyViolationsI :=
  funext fun g => (graphBodyViolationsI_eq g).symm

@[csimp] theorem speciesViolations_csimp : @speciesViolations = @speciesViolationsFast :=
  speciesViolations_eq_fast

@[csimp] theorem speciesIsDl_eq_fast : @speciesIsDl = @speciesIsDlFast := by
  funext pDoc pMerged hc cDoc uMerged av
  simp only [speciesIsDl, speciesIsDlFast, speciesViolations_eq_fast]

@[csimp] theorem speciesViolationsFunctional_eq_fast :
    @speciesViolationsFunctional = @speciesViolationsFunctionalFast := by
  funext p hc u
  simp only [speciesViolationsFunctional, speciesViolationsFunctionalFast, graphBodyViolationsI_eq]

@[csimp] theorem speciesIsDlFunctional_eq_fast :
    @speciesIsDlFunctional = @speciesIsDlFunctionalFast := by
  funext p hc u
  simp only [speciesIsDlFunctional, speciesIsDlFunctionalFast,
    speciesViolationsFunctional_eq_fast]

#print axioms documentRows_spec
#print axioms interiorSelfViolations_iff
#print axioms topObject_chain
#print axioms topDataPredicate_rejected
#print axioms topData_annotation
#print axioms annotationIriProperty_no_punning
#print axioms mem_typedOpes
#print axioms inverse_mem_typedOpes
#print axioms transitive_characteristic_rejected
#print axioms opeOfSubjectI_eq
#print axioms simpleRoleViolationsI_eq
#print axioms speciesIsDl_congr
#print axioms speciesIsDlFunctional_congr
#print axioms speciesViolations_eq_fast
#print axioms graphBodyViolationsI_eq
#print axioms anonymousIndividualViolationsI_eq
#print axioms namedLinkCounts_getD
#print axioms spIndexOf_getD
#print axioms dedupStrsFast_eq
#print axioms collectionMembersI_eq

end L4Factoidal.OWL.SyntaxDL
