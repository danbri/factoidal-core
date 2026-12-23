/-
OWL 2 Structural Specification §§3.2–3.4. Publication at the
series IRI switches from /2.0 to /3.0. A request for /2.0 can be
redirected to a local copy without changing the published addresses.
-/
import L4Factoidal.OWL.OntologyDocuments

namespace L4Factoidal.OWL.Struct.Documents.Tests
open L4Factoidal.RDF Snapshot

private def name : WfIri := ⟨"http://www.example.com/my",rfl⟩
private def version : Bool → WfIri
  | false => ⟨"http://www.example.com/my/2.0",rfl⟩
  | true => ⟨"http://www.example.com/my/3.0",rfl⟩
private def localCopy : WfIri := ⟨"file:///usr/local/ontologies/imported.v20.owl",rfl⟩

-- For this example both version-specific addresses are available
-- throughout. Only the choice of current version changes.
private def published (now : Bool) : Snapshot Bool Bool Unit Unit where
  source o := ⟨some name,some (version o),fun _ => False,fun _ => False,fun _ => False⟩
  document := id
  convert := id
  associated _ := rfl
  access i o := i = version o ∨ i = name ∧ o = now
  locatable o := ⟨version o,.inl rfl⟩
  current o := o = now
  named _ _ := ⟨name,rfl⟩
  series _ _ h := ⟨now,rfl,h,fun _ eq _ => eq⟩

theorem addresses (n : Bool) : (published n).Recommended := by
  rintro o i h
  change some name = some i at h
  cases h
  constructor
  · rintro (h | h)
    · cases h
    · exact .inr ⟨rfl,h⟩
  · intro v hv
    exact .inl (Option.some.inj hv).symm

theorem archived (n : Bool) : (published n).Archived := by
  rintro o _ _ old j (h | ⟨_,eq⟩)
  · exact congrArg some h.symm
  · exact False.elim (old eq)

theorem single (n : Bool) : (published n).SingleValued := by
  intro i x y
  change i = version x ∨ i = name ∧ x = n → i = version y ∨ i = name ∧ y = n → x = y
  rintro (rfl | ⟨rfl,rfl⟩) (h | ⟨h,e⟩)
  · cases x <;> cases y <;> revert h <;> decide
  · cases x <;> exfalso <;> revert h <;> decide
  · cases y <;> exfalso <;> revert h <;> decide
  · exact e.symm

theorem switch :
    (published false).resolves (published false).access name false ∧
    (published true).resolves (published true).access name true ∧
    (published false).resolves (published false).access (version false) false ∧
    (published true).resolves (published true).access (version false) false ∧
    ¬ (published true).resolves (published true).access name false :=
  replacement (addresses false) (addresses true) rfl rfl (by decide) (single true)
    rfl rfl rfl rfl rfl

-- Swap the two addresses in the client's private store. A public
-- request using the cache location still has no result.
private def redirect (i : WfIri) :=
  if i = version false then localCopy else if i = localCopy then version false else i

private def fetch (i : WfIri) (d : Bool) :=
  if i = localCopy then d = false
  else if i = version false then False
  else (published true).access i d

theorem correct : (published true).Preserves fetch redirect := by
  intro i d
  have ne : localCopy ≠ version false := by decide
  by_cases e : i = localCopy
  · subst i
    cases d <;> simp [redirect,fetch,published,ne,Ne.symm ne] <;> decide
  by_cases v : i = version false
  · subst i
    cases d <;> simp [redirect,fetch,published] <;> decide
  simp [redirect,fetch,v,e]

theorem same_imports :
    Imports.Closure ((published true).edge (fun i => fetch (redirect i))) =
    Imports.Closure ((published true).edge (published true).access) :=
  correct.closure

#print axioms addresses
#print axioms archived
#print axioms single
#print axioms switch
#print axioms correct
#print axioms same_imports
end L4Factoidal.OWL.Struct.Documents.Tests
