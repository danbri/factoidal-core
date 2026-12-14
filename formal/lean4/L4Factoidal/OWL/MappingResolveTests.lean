import L4Factoidal.OWL.MappingResolveDirect
import L4Factoidal.OWL.MappingResolveConformance

/-! End-to-end controls for finite RDF document retrieval, OWL 2 Structural
Specification §3.6 and Mapping to RDF Graphs §3. The in-memory catalog
contains both reachable and unreachable documents. -/
namespace L4Factoidal.OWL.Mapping.ResolveTests
open L4Factoidal.RDF Struct L4Factoidal.OWL.Mapping.Resolve

private def a : WfIri := ⟨"urn:doc:A",rfl⟩
private def b : WfIri := ⟨"urn:doc:B",rfl⟩
private def c : WfIri := ⟨"urn:doc:C",rfl⟩
private def bad : WfIri := ⟨"urn:doc:bad",rfl⟩
private def entry : WfIri := ⟨"urn:access:entry",rfl⟩
private def alias1 : WfIri := ⟨"urn:access:1",rfl⟩
private def alias2 : WfIri := ⟨"urn:access:2",rfl⟩
private def k : WfIri := ⟨"urn:class:K",rfl⟩
private def p : WfIri := ⟨"urn:property:P",rfl⟩
private def x : WfIri := ⟨"urn:individual:X",rfl⟩
private def y : WfIri := ⟨"urn:individual:Y",rfl⟩

private def catalog (rows : List (WfIri × List Triple))
    (aliases : List (WfIri × WfIri) := []) : Retrieval where
  resolve i := aliases.lookup i <|> if (rows.lookup i).isSome then some i else none
  load i := (rows.lookup i).map FiniteGraph.ofList

private def fails (r : Retrieval) (limits : Limits) (start : WfIri) (expected : Failure) : Bool :=
  match read r limits start with
  | .error err => err == expected
  | .ok _ => false

private def same (xs ys : List WfIri) := xs.length == ys.length && ys.all xs.contains
private def header (i : WfIri) := typeTriple (.iri i) owlOntology
private def link (owner access : WfIri) : Triple := ⟨.iri owner,owlImports,.iri access⟩
private def declK := typeTriple (.iri k) owlClass
private def declP := typeTriple (.iri p) owlObjectProperty
private def fact := typeTriple (.iri x) k
private def edge : Triple := ⟨.iri x,p,.iri y⟩

private def declares (kind : EntityKind) (name : WfIri) : Axiom → Bool
  | .declaration [] kind' name' => kind' == kind && name' == name
  | _ => false
private def hasK : Axiom → Bool
  | .classAssertion [] (.cls i) (.named s) => i == k && s == x
  | _ => false
private def hasEdge : Axiom → Bool
  | .objectPropertyAssertion [] (.prop i) (.named s) (.named t) => i == p && s == x && t == y
  | _ => false

private def matchesDoc (o : Ontology) (id : WfIri) (links : List WfIri)
    (expected : List (Axiom → Bool)) : Bool :=
  o.iri == some id && same o.imports links && o.axioms.length == expected.length &&
    expected.all fun test => o.axioms.countP test == 1

-- A imports B, B imports C, C imports B. K comes from C and P comes
-- from B. Each document keeps just its own axioms and direct links.
private def cyclic := catalog
  [(a,[header a, link a b, fact, link a b]),
   (b,[header b, link b c, fact, declP]),
   (c,[header c, link c b, declK, edge]),
   (bad,[header a,header b])]

#guard match read cyclic ⟨3,1⟩ a with
  | .ok result =>
    result.root == a && same result.keys [a,b,c] &&
    matchesDoc (result.docs a) a [b] [hasK] &&
    matchesDoc (result.docs b) b [c] [hasK,declares .objectProperty p] &&
    matchesDoc (result.docs c) c [b] [declares .cls k,hasEdge]
  | _ => false
#guard fails cyclic ⟨1,0⟩ bad (.header bad)
#guard fails cyclic ⟨2,1⟩ a (.documentLimit a)
#guard fails cyclic ⟨3,0⟩ a (.includeLimit a)

-- The importer sees the child's declaration. The child cannot borrow
-- an undeclared class from its parent simply because both were fetched.
private def forward := catalog [(a,[header a,link a b,fact]),(b,[header b,declK])]
private def backward := catalog [(a,[header a,link a b,declK]),(b,[header b,fact])]
#guard match read forward ⟨2,1⟩ a with
  | .ok result => matchesDoc (result.docs a) a [b] [hasK] &&
    matchesDoc (result.docs b) b [] [declares .cls k]
  | _ => false
#guard fails backward ⟨2,1⟩ a (.population b)

-- Distinct access IRIs may lead to one document key. Retain both IRIs
-- in the structural document, and charge only one key to the traversal.
private def redirected := catalog
  [(a,[header a,link a alias1,link a alias2,fact]),(b,[header c,declK])]
  [(entry,a),(alias1,b),(alias2,b)]
#guard match read redirected ⟨2,2⟩ entry with
  | .ok result =>
    result.root == a && same result.keys [a,b] &&
    matchesDoc (result.docs a) a [alias1,alias2] [hasK] &&
    matchesDoc (result.docs b) c [] [declares .cls k]
  | _ => false
#guard fails redirected ⟨1,2⟩ entry (.documentLimit a)
#guard fails redirected ⟨2,1⟩ entry (.includeLimit a)

-- A headerless include contributes local triples. Its new request is
-- processed in the same document, and only C remains an import.
private def included := catalog
  [(a,[header a,link a b,fact,edge]),(b,[declK,link a c]),(c,[header c,declP])]
#guard match read included ⟨2,2⟩ a with
  | .ok result =>
    same result.keys [a,c] &&
    matchesDoc (result.docs a) a [c] [declares .cls k,hasK,hasEdge] &&
    matchesDoc (result.docs c) c [] [declares .objectProperty p]
  | _ => false
#guard fails included ⟨2,1⟩ a (.includeLimit a)
#guard fails included ⟨1,2⟩ a (.documentLimit a)

-- Failure to resolve an access IRI differs from a failed graph load.
private def partialRows := [(a,[header a,link a b]),(b,[header b,link b alias1])]
#guard fails (catalog partialRows) ⟨3,1⟩ a (.unresolved alias1)
#guard fails (catalog partialRows [(alias1,c)]) ⟨3,1⟩ a (.unavailable c)
#guard fails (catalog []) ⟨1,0⟩ entry (.unresolved entry)
#guard fails (catalog [] [(entry,a)]) ⟨1,0⟩ entry (.unavailable a)
#guard fails (catalog [(a,[header a,link a bad]),(bad,[header b,header c])])
  ⟨2,1⟩ a (.header bad)

-- Zero pair budget suffices in the absence of imports.
#guard match read forward ⟨1,0⟩ b with
  | .ok result => same result.keys [b] && matchesDoc (result.docs b) b [] [declares .cls k]
  | _ => false

-- Unsupported RDF input must be detected before axiom matching.
private def quoted : Triple := ⟨.iri x,p,.tripleTerm (.iri x) p (.iri y)⟩
#guard fails (catalog [(a,[header a,link a b]),(b,[header b,quoted])]) ⟨2,1⟩ a (.input b)
#guard fails (catalog [(a,[header a,link a b]),(b,[quoted])]) ⟨1,1⟩ a (.input a)

-- Retrieval here provides scoped anonymous individuals. A collision
-- across documents is a client error, not an inconsistency conclusion.
private def scopedPair (label : BNodeId) := catalog
  [(a,[header a,link a b,typeTriple (.bnode "first") k]),
   (b,[header b,declK,typeTriple (.bnode label) k])]
#guard fails (scopedPair "first") ⟨2,1⟩ a .sharedAnonymous
#guard match read (scopedPair "second") ⟨2,1⟩ a with
  | .ok result => same result.keys [a,b] &&
    (result.docs a).axioms.length == 1 && (result.docs b).axioms.length == 2
  | _ => false

-- Two parents include the same headerless graph. Each gets a local
-- anonymous individual, even when both original graphs are ground.
private def sharedInclude := catalog
  [(a,[header a,link a b,link a c]),(b,[header b,link b c]),
   (c,[declK,typeTriple (.bnode "same") k])]
#guard match read sharedInclude ⟨2,2⟩ a with
  | .ok result => same result.keys [a,b] &&
    (result.docs a).axioms.length == 2 && (result.docs b).axioms.length == 2
  | _ => false

-- The conclusion needs the imported subclass axiom. Only the logical
-- projection sees it together with the assertion from the root.
private def superClass : WfIri := ⟨"urn:class:Super",rfl⟩
private def hierarchy := catalog
  [(a,[header a,link a b,fact]),
   (b,[header b,declK,typeTriple (.iri superClass) owlClass,
       ⟨.iri k,rdfsSubClassOf,.iri superClass⟩]),
   (c,[header c,typeTriple (.iri superClass) owlClass,typeTriple (.iri x) superClass])]
#guard match read hierarchy ⟨2,1⟩ a, read hierarchy ⟨1,0⟩ c with
  | .ok premise, .ok goal =>
    (Direct.consistency premise.logical).answer == some true &&
    (Direct.entailment premise.logical goal.logical).answer == some true &&
    (Direct.entailment (premise.docs a) goal.logical).answer == none &&
    (Direct.entailment (premise.docs b) goal.logical).answer != some true
  | _,_ => false

-- The RDF/XML judgement and augmented retrieval are different inputs.
-- For any failed starting lookup, Full remains available. The RL checker
-- can take the document under RDF-Based Semantics only.
private theorem missing_start {V : Type} (standard : DS.DatatypeMap V)
    (d : RdfInput WfIri) (xml : d.xml) (missing : d.resolve d.start = none) :
    (d.document standard).inLanguage .full ∧
    Conformance.Checker.rl.accepts .rdfBased (d.document standard) ∧
    ¬ Conformance.Checker.rl.accepts .direct (d.document standard) ∧
    ∀ p : Profiles.Profile, ¬ (d.document standard).inLanguage p.language := by
  have noDL : ¬ d.dlStructure standard := d.unresolved missing _
  refine ⟨xml,(d.rl_rdf_iff standard).mpr xml,?_,?_⟩
  · rw [d.rl_direct_iff,d.dl_iff]
    exact fun h => noDL h.2
  · intro p h
    exact noDL (d.profile_dl standard p ((d.profile_iff standard p).mp h).2)

#print axioms missing_start

end L4Factoidal.OWL.Mapping.ResolveTests
