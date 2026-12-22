import L4Factoidal.OWL.MappingHeaderFailureCheck

/-! Header failures are stronger than refusals by a partial reader. -/
namespace L4Factoidal.OWL.Mapping.HeaderFailureCheck.Tests
open L4Factoidal.RDF

private def a : WfIri := ⟨"urn:a", rfl⟩
private def b : WfIri := ⟨"urn:b", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def target : WfIri := ⟨"urn:target", rfl⟩
private def x := typeTriple (.iri a) owlOntology
private def y := typeTriple (.iri b) owlOntology
private def link : Triple := ⟨.iri a, owlImports, .iri target⟩
private def arrow : Triple := ⟨.iri a, p, .iri b⟩
private def typed := typeTriple (.iri p) owlOntologyProperty
private def unavailable : Fetch := fun _ => none
private def supplied (ts : List Triple) : Fetch :=
  fun i => if i == target then some (.ofList ts) else none

#guard headerless (.ofList [])
#guard headerless (.ofList [typeTriple (.iri a) owlClass,link])
#guard blocked unavailable (.ofList [arrow])
#guard !blocked unavailable (.ofList [typeTriple (.bnode "x") owlOntology])
#guard !blocked unavailable (.ofList [x,x])
#guard blocked unavailable (.ofList [x,y,arrow])
#guard blocked unavailable (.ofList [arrow,y,x,y])
#guard !blocked unavailable (.ofList [x,y,arrow,typed])
#guard blocked unavailable (.ofList [x,⟨.iri a,owlVersionIRI,.iri a⟩,⟨.iri a,owlVersionIRI,.iri b⟩])

-- A valid Table 4 match can leave an unusable version triple.
private def leftover : Triple := ⟨.iri a,owlVersionIRI,.literal (Literal.string "bad")⟩
#guard (checkedHeader [x,leftover]).isNone
#guard !blocked unavailable (.ofList [x,leftover])

-- A headerless include can supply the missing exclusion evidence.
#guard !noMerges (supplied [typed]) (.ofList [x,y,arrow,link])
#guard !blocked (supplied [typed]) (.ofList [x,y,arrow,link])
#guard blocked unavailable (.ofList [x,y,arrow,link])
#guard blocked (supplied [x]) (.ofList [x,y,arrow,link])

-- Only a real import of the ambiguous document blocks this family.
#guard blockedImport (supplied [x,y]) (.ofList [x,link]) == some target
#guard (blockedImport (supplied [x,y]) (.ofList [x])).isNone
#guard (blockedImport (supplied [x,y]) (.ofList [y,link])).isNone
#guard (blockedImport (supplied [x,y,arrow,typed]) (.ofList [x,link])).isNone
#guard (blockedImport (supplied [typed]) (.ofList [x,link])).isNone
#guard (blockedImport unavailable (.ofList [x,link])).isNone

-- The graph-level result excludes every set of imported declarations.
example {fetch : WfIri → Option GraphDen} {ds : Declarations} {o : StructuralOntology} :
    ¬ Maps fetch (.ofList [typeTriple (.iri a) owlClass]) ds o := by
  apply Include.Headerless.no_maps
  intro z
  simp [typeTriple, show owlOntology ≠ owlClass by decide]

end L4Factoidal.OWL.Mapping.HeaderFailureCheck.Tests
