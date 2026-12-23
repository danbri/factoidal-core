/-
Check the ground RDF/XML graphs used by ImportChainTests against
all.rdf. A document supplied by the catalogue is available for
retrieval. Only the separately proved import relation determines
whether it contributes to a premise.

The flat XML records retain multiplicities and wrapper syntax labels
that the general catalogue reader does not need. Graph comparison,
in contrast, is extensional.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.RdfBased.ImportComparison

namespace OwlImportChains
open OwlProbe L4Factoidal.XML L4Factoidal.RDF Spec2004
open L4Factoidal.OWL.RdfBased.ImportChains

abbrev Entry := String × List Attribute × List Node
private def ns := "http://www.w3.org/2007/OWL/testOntology#"
private def ids := "http://owl.semanticweb.org/id/"

private def same (xs ys : List Statement) : Bool :=
  xs.all (fun t => decide (t ∈ ys)) && ys.all (fun t => decide (t ∈ xs))

private theorem same_iff (xs ys : List Statement) :
    same xs ys ↔ graph xs = graph ys := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun both => Graph2004.ext fun t => ⟨both.1 t,both.2 t⟩
  · intro eq
    exact ⟨fun t => (Iff.of_eq (congrFun eq t)).mp,fun t => (Iff.of_eq (congrFun eq t)).mpr⟩

/-- Refuse blank nodes and literals. The three comparisons require
only IRIs and hence no choice of blank-node correspondence. -/
private def document (base : String) (src : Option String) : Option (List Statement) := do
  let some text := src | none
  let .ok triples := parseDoc "ground document" base text | none
  triples.mapM fun
    | ⟨.iri s,p,.iri u⟩ => some ⟨.iri s,p,.iri u⟩
    | _ => none

private def resources (kids : List Node) (key : String) : List String :=
  kids.filterMap fun
    | .element tag attrs _ =>
        if tag == key then some ((attrValue attrs "rdf:resource").getD "") else none
    | _ => none

private def unique (xs : List String) : Bool :=
  !xs.contains "" && xs.eraseDups.length == xs.length

private def exactly (xs ys : List String) : Bool :=
  unique xs && unique ys && xs.length == ys.length && ys.all (xs.contains ·)

private def tags (kids : List Node) : List String :=
  kids.filterMap fun
    | .element name _ _ => some name
    | _ => none

structure Support where
  wrapper : String
  iri : String
  statements : List Statement

/-- Each referenced wrapper must have one input document and one
ontology identity. An aliasing second wrapper would make retrieval
ambiguous even if the two texts happened to agree. -/
private def support (entries : List Entry) (w : String) : Option Support := do
  let [("owl:Thing",attrs,kids)] := entries.filter (fun (_,attrs,_) =>
    attrValue attrs "rdf:about" == some w) | none
  guard (exactly (tags kids) ["test:importedOntologyIRI","test:normativeSyntax","test:rdfXmlInputOntology"])
  guard (resources kids "test:normativeSyntax" == [ns ++ "RDFXML"])
  let d ← readImportDoc attrs kids
  guard (!d.ontIri.isEmpty)
  let owners := entries.filter fun (_,_,children) =>
    (resources children "test:importedOntologyIRI").contains d.ontIri
  guard (owners.length == 1)
  let statements ← document d.ontIri d.text
  return ⟨w,d.ontIri,statements⟩

structure Presentation where
  root : List Statement
  documents : List Support
  goal : List Statement

/-- Read all labelled support documents, including the unused one
in the non-entailment test. Test identity and expected polarity play
no part in matching the graphs. -/
def read (entries : List Entry) (c : Case) : Option Presentation := do
  guard (!c.imports.isEmpty && unique c.imports)
  let root ← document c.iri c.premise
  let goal ← document c.iri (c.conclusion <|> c.nonConclusion)
  let documents ← c.imports.mapM (support entries)
  return ⟨root,documents,goal⟩

private def corresponds (d : Support) (slot : WfIri × List Statement) : Bool :=
  d.iri == slot.1.val && same d.statements slot.2

def matchesSample (p : Presentation) (s : Sample) : Bool :=
  unique (p.documents.map (·.wrapper)) && unique (p.documents.map (·.iri)) &&
    unique (s.documents.map (·.1.val)) &&
    (same p.root s.root && same p.goal s.goal &&
      (s.documents.all fun x => p.documents.any (corresponds · x)) &&
      (p.documents.all fun d => s.documents.any (corresponds d)))

/-- A match identifies both fixed graphs and exactly the same set of
named auxiliary graphs. No document order is imposed. -/
theorem graph_sets {p : Presentation} {s : Sample} (ok : matchesSample p s) :
    graph p.root = graph s.root ∧ graph p.goal = graph s.goal ∧
    (∀ x ∈ s.documents, ∃ d ∈ p.documents, d.iri = x.1.val ∧ graph d.statements = graph x.2) ∧
    (∀ d ∈ p.documents, ∃ x ∈ s.documents, d.iri = x.1.val ∧ graph d.statements = graph x.2) := by
  have sets := (Bool.and_eq_true_iff.mp ok).2
  simpa only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,corresponds,
    beq_iff_eq,same_iff,and_assoc] using sets

open L4Factoidal.OWL.RdfBased.Rdf2004.SuppliedGraphs

def Presentation.store (p : Presentation) : Store :=
  fun u g => ∃ d ∈ p.documents, d.iri = u.val ∧ g = graph d.statements

/-- Comparing documents in both directions preserves the whole lookup
relation and thus the premises of all three semantic questions. -/
theorem questions {p : Presentation} {s : Sample} (ok : matchesSample p s) :
    (· = graph p.root) = s.rootOnly ∧
    (fun g => g = graph p.root ∨ ∃ u, p.store u g) = s.allGraphs ∧
    Reach p.store (graph p.root) = s.selected ∧
    (· = graph p.goal) = answer s := by
  obtain ⟨root,goal,toDocs,fromDocs⟩ := graph_sets ok
  have stores : p.store = s.store := by
    funext u g
    apply propext
    constructor
    · rintro ⟨d,mem,iri,rfl⟩
      obtain ⟨⟨v,ts⟩,m,eq,sameGraph⟩ := fromDocs d mem
      have vu : v = u := Subtype.ext (eq.symm.trans iri)
      subst v
      exact ⟨ts,m,sameGraph⟩
    · rintro ⟨ts,mem,rfl⟩
      obtain ⟨d,m,eq,sameGraph⟩ := toDocs (u,ts) mem
      exact ⟨d,m,eq,sameGraph.symm⟩
  rw [stores,root,goal]
  exact ⟨rfl,rfl,rfl,rfl⟩

private def checkMetadata (entries : List Entry) (c : Case) (kids : List Node) (p : Presentation)
    (number : String) (positive : Bool) (links : List (String × WfIri)) : Bool := Id.run do
  let id := "WebOnt-imports-" ++ number
  let iri := ids ++ "TestCase-3AWebOnt-2Dimports-2D" ++ number
  let task := if positive then "PositiveEntailmentTest" else "NegativeEntailmentTest"
  let target := if positive then "test:rdfXmlConclusionOntology" else "test:rdfXmlNonConclusionOntology"
  let assertions := entries.filter fun (tag,_,children) =>
    tag == "owl:NegativePropertyAssertion" && (resources children "owl:sourceIndividual").contains c.iri
  let [(_,_,negative)] := assertions | return false
  let wrappers := links.map fun (suffix,ontology) =>
    let w := ids ++ "WebOnt-2Dimports-2D" ++ number ++ "-2Dimport-2Dsupport" ++ number ++ "-2D" ++ suffix
    (w,ontology.val)
  let labels := tags kids
  return c.id == id && c.iri == iri && statusOf c == "Proposed" &&
    labels.count "test:identifier" == 1 && labels.count "test:rdfXmlPremiseOntology" == 1 &&
    labels.count target == 1 && c.conclusion.isSome == positive && c.nonConclusion.isSome == !positive &&
    c.inputOntology.isNone && c.profiles.isEmpty && c.alternatives.isEmpty &&
    !c.fsPremise && c.fsConclusionText.isNone && c.fsNonConclusionText.isNone &&
    c.owlXmlPremise.isNone && c.owlXmlConclusion.isNone && c.owlXmlNonConclusion.isNone &&
    exactly c.types ["ConsistencyTest",task] &&
    exactly (resources kids "rdf:type") [ns ++ "ConsistencyTest",ns ++ task] &&
    resources kids "test:status" == [ns ++ "Proposed"] &&
    resources kids "test:normativeSyntax" == [ns ++ "RDFXML"] &&
    exactly (resources kids "test:semantics") [ns ++ "DIRECT",ns ++ "RDF-BASED"] &&
    resources kids "test:species" == [ns ++ "FULL"] &&
    resources negative "owl:sourceIndividual" == [iri] &&
    resources negative "owl:assertionProperty" == [ns ++ "species"] &&
    resources negative "owl:targetIndividual" == [ns ++ "DL"] &&
    exactly (resources kids "test:importedOntology") (wrappers.map Prod.fst) &&
    wrappers.all fun (w,u) => p.documents.any fun d => d.wrapper == w && d.iri == u

private def review : IO Unit := do
  let src ← IO.FS.readFile "../../third_party/testing/owl/all.rdf"
  let .ok doc := parseXML src | throw (IO.userError "Cannot parse all.rdf")
  let entries := elementsOfAux doc.root
  let cases := entries.filterMap fun (tag,attrs,kids) =>
    if tag == "test:TestCase" then some (readCase attrs kids,kids) else none
  unless unique (cases.map (·.1.id)) && unique (cases.map (·.1.iri)) do
    throw (IO.userError "Missing or duplicate test identity")
  let inputs := cases.filterMap fun (c,kids) => (read entries c).map fun p => (c,kids,p)
  IO.println "ROW\tid\ttype\tstatus\trootOnly\twithSupport\tselected\tiri"
  -- Comparison.checked proves all three verdicts and model obligations.
  -- The expected task polarity is inspected only for catalogue integrity.
  for (result,number,positive,links) in
      [(direct,"001",true,[("A",doc1)]),
       (unlinked,"002",false,[("A",doc2)]),
       (transitive,"003",true,[("A",doc3a),("B",doc3b)])] do
    let selected := if result.linked then "entailment" else "non-entailment"
    let [(c,kids,p)] := inputs.filter (fun (_,_,p) => matchesSample p result.sample) |
      throw (IO.userError s!"Expected one matching import dataset for sample {number}")
    unless checkMetadata entries c kids p number positive links do
      throw (IO.userError s!"Wrong catalogue metadata for import sample {number}")
    for kind in c.types do
      let (root,all,linked) := if kind == "ConsistencyTest" then
        ("consistent","consistent","consistent")
      else ("non-entailment","entailment",selected)
      IO.println s!"ROW\t{c.id}\t{kind}\t{statusOf c}\t{root}\t{all}\t{linked}\t{c.iri}"

private def firstDoc : Support := ⟨"A",doc3a.val,firstSupport.reverse ++ firstSupport⟩
private def secondDoc : Support := ⟨"B",doc3b.val,secondSupport⟩
private def control : Presentation := ⟨sample3.root.reverse,[secondDoc,firstDoc],sample3.goal⟩

#guard matchesSample control sample3
#guard !matchesSample {control with documents := [firstDoc]} sample3
#guard !matchesSample {control with documents := [firstDoc,secondDoc,⟨"C",doc1.val,[]⟩]} sample3
#guard !matchesSample {control with documents := [firstDoc,{secondDoc with wrapper := "A"}]} sample3
#guard !matchesSample {control with documents := [firstDoc,{secondDoc with iri := doc3a.val}]} sample3
#guard !matchesSample {control with documents := [firstDoc,{secondDoc with statements := firstSupport}]} sample3
#guard !matchesSample {control with goal := sample2.goal} sample3
#guard !matchesSample {control with root := sample2.root} sample3
#print axioms graph_sets
#print axioms questions
#eval review

end OwlImportChains
