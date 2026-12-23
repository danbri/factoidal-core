/-
Fixture identity check for the three graphs in ImportExampleTests.
Keep the catalogue reader and the choice of auxiliary document here.
No semantic answer is inferred from the case name or its expected type.
-/
import Harness.OwlRdfReplay
import L4Factoidal.OWL.RdfBased.ImportExampleTests

namespace OwlImportExample
open OwlProbe L4Factoidal.RDF Spec2004
open L4Factoidal.OWL.RL
open L4Factoidal.OWL.RdfBased.ImportExample
open L4Factoidal.OWL.RdfBased.VocabularyTables (owlOntology owlImports)

-- Only resource triples occur in the three source documents.
private def statement (t : Triple) : Option Statement :=
  match t.o with
  | .iri u => some ⟨t.s,t.p,.iri u⟩
  | .bnode b => some ⟨t.s,t.p,.bnode b⟩
  | .literal _ | .tripleTerm .. => none

private def document (label base : String) (text : Option String) :
    Except String (List Statement) := do
  let some src := text | throw s!"Missing {label}"
  let xs ← parseDoc label base src
  let some ts := xs.mapM statement | throw s!"Literal in {label}"
  return ts

private def same (xs ys : List Statement) : Bool :=
  xs.all (fun t => decide (t ∈ ys)) && ys.all (fun t => decide (t ∈ xs))

private theorem same_iff (xs ys : List Statement) :
    same xs ys ↔ (fun t => t ∈ xs) = (fun t => t ∈ ys) := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun both => Graph2004.ext fun t => ⟨both.1 t,both.2 t⟩
  · intro eq
    exact ⟨fun t => (Iff.of_eq (congrFun eq t)).mp,fun t => (Iff.of_eq (congrFun eq t)).mpr⟩

private def input : List Statement :=
  [⟨.iri main,rdfType,.iri owlOntology⟩,⟨.iri main,owlImports,.iri aux⟩,⟨.iri socrates,rdfType,.iri man⟩]

private def imported : List Statement :=
  [⟨.iri aux,rdfType,.iri owlOntology⟩,⟨.iri man,rdfType,.iri owlClass⟩,
   ⟨.iri man,rdfsSubClassOf,.iri mortal⟩,⟨.iri mortal,rdfType,.iri owlClass⟩]

private def conclusion (b : BNodeId) : List Statement :=
  [⟨.bnode b,rdfType,.iri owlOntology⟩,⟨.iri socrates,rdfType,.iri mortal⟩,
   ⟨.iri mortal,rdfType,.iri owlClass⟩]

private theorem graphs :
    ((fun t => t ∈ input) = root) ∧ ((fun t => t ∈ imported) = support) ∧
    ((fun t => t ∈ conclusion "b0") = goal) := by
  refine ⟨Graph2004.ext ?_,Graph2004.ext ?_,Graph2004.ext ?_⟩ <;>
    simp [input,imported,conclusion,root,support,goal]

private theorem blank_renaming (b : BNodeId) : goal.Iso (fun t => t ∈ conclusion b) := by
  have copy : goal.rename (fun _ => b) = (fun t => t ∈ conclusion b) := by
    apply Graph2004.ext
    intro t
    simp only [conclusion,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨s,mem,rfl⟩
      rcases mem with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨_,.inl rfl,rfl⟩
      · exact ⟨_,.inr (.inl rfl),rfl⟩
      · exact ⟨_,.inr (.inr rfl),rfl⟩
  rw [← copy]
  apply Graph2004.iso_rename (r := fun _ => "b0")
  rintro x ⟨t,mem,use⟩
  rcases mem with rfl | rfl | rfl <;> simp [Statement.Uses] at use
  exact use

private def inspect (catalogue : Catalog) (c : Case) : Except String Unit := do
  let [w] := c.imports | throw "Expected one import reference"
  let [d] := catalogue.imports.filter (·.wrapper == w) | throw "Unresolved or ambiguous import"
  unless d.ontIri == aux.val do throw "Unexpected auxiliary ontology IRI"
  let xs ← document "root" c.iri c.premise
  let ys ← document "auxiliary" d.ontIri d.text
  let zs ← document "goal" c.iri c.conclusion
  unless same xs input && same ys imported do throw "Unexpected premise graphs"
  unless zs.any (fun t => match t.s with
      | .bnode b => same zs (conclusion b)
      | _ => false) do throw "Unexpected conclusion graph"

#print axioms same_iff
#print axioms graphs
#print axioms blank_renaming

/-- Try the verified graph pattern on every RDF/XML case that the
main review set aside for imports. The link check and both premises
are required even for the comparison with the root alone. -/
private def review : IO Unit := do
  let some catalogue ← readCatalog "../../third_party/testing/owl/all.rdf" |
    throw (IO.userError "Missing OWL catalogue")
  let inputs := catalogue.cases.filter fun c =>
    c.semantics.contains "RDF-BASED" && c.normSyntax.contains "RDFXML" && !c.imports.isEmpty
  let readings := inputs.map fun c => (c,inspect catalogue c)
  IO.println "ROW\tid\ttype\tstatus\trootOnly\twithSupport\tiri"
  let mut total := 0
  let mut checked := 0
  for kind in OwlRdfReplay.reasoning do
    for (c,reading) in readings do
      unless c.types.contains kind do continue
      let (single,both) := match reading,kind with
        | .ok (), "PositiveEntailmentTest" => ("non-entailment","entailment")
        | .ok (), "ConsistencyTest" => ("consistent","consistent")
        | _, _ => ("unknown","unknown")
      IO.println s!"ROW\t{c.id}\t{kind}\t{statusOf c}\t{single}\t{both}\t{c.iri}"
      total := total + 1
      if both != "unknown" then checked := checked + 1
  unless total == 12 && checked == 2 do
    throw (IO.userError s!"Review changed import evidence ({checked} of {total})")

#eval review

end OwlImportExample
