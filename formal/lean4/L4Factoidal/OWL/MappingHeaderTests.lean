/-
Controls for OWL 2 Mapping to RDF Graphs, §3.1.2, Table 4.
An exact header match and absence of stray reserved predicates are
different conditions. All inputs are post-include RDF presentations.
-/
import L4Factoidal.OWL.MappingHeaderCheck

namespace L4Factoidal.OWL.Mapping.HeaderTests
open L4Factoidal.RDF

private def a : WfIri := ⟨"urn:alpha", rfl⟩
private def b : WfIri := ⟨"urn:beta", rfl⟩
private def c : WfIri := ⟨"urn:gamma", rfl⟩
private def p : WfIri := ⟨"urn:ontologyProp", rfl⟩
private def x : Subject := .iri a
private def y : Subject := .bnode "other"
private def z : Subject := .bnode "another"
private def typing (s : Subject) : Triple := ⟨s, rdfType, .iri owlOntology⟩
private def version (s : Subject) (o : Term) : Triple := ⟨s, owlVersionIRI, o⟩
private def imp (s : Subject) (o : Term) : Triple := ⟨s, owlImports, o⟩
private def ontologyProp : Triple := ⟨.iri p, rdfType, .iri owlOntologyProperty⟩
private def arrow (s t : Subject) : Triple := ⟨s, p, t.toTerm⟩
private def note : Triple := ⟨x, rdfsComment, .literal (Literal.string "note")⟩

private def has (xs : List Triple) (s : Subject) (v : Option WfIri) : Bool :=
  (checkedHeader xs).any fun r => r.node == s && r.version == v

-- Header identity includes the original blank node.
#guard (extractHeader []).isNone
#guard (extractHeader [note]).isNone
#guard has [typing x] x none
#guard has [typing y] y none
#guard (extractHeader [typing x, typing y]).isNone
#guard (extractHeader [typing y, typing z]).isNone
#guard has [typing y, typing y] y none

-- The only disqualifying triple pattern is u w x with both types.
-- An excluded ontology type remains present until Table 5.
#guard has [typing x, typing y, ontologyProp, arrow x y] x none
#guard has [typing x, typing y, ontologyProp, arrow y x] y none
#guard (extractHeader [typing x, typing y, arrow y x]).isNone
#guard has [typing x, ontologyProp, arrow y x] x none
#guard (extractHeader [typing x, ontologyProp, arrow x x]).isNone
#guard (extractHeader [typing x, typing y, ontologyProp, arrow x y, arrow y x]).isNone
#guard (checkedHeader [typing x, typing y, ontologyProp, arrow x y]).any
    (fun r => r.rest.contains (typing y) && r.rest.contains ontologyProp && r.rest.contains (arrow x y))

-- Version IRI may equal ontology IRI (Structural Specification §3.1).
#guard has [typing x, version x (.iri a)] x (some a)
#guard has [version x (.iri b), typing x, version x (.iri b)] x (some b)
#guard (extractHeader [typing x, version x (.iri b), version x (.iri c)]).isNone

-- Nonmatching triples survive extraction. The check targeting DL
-- requires these reserved predicates to be consumed by the header.
private def invalid : Term := .literal (Literal.string "urn:beta")
private def unmatched (s : Subject) (t : Triple) : Bool :=
  let xs := [typing s, t]
  (extractHeader xs).any (fun r => r.version.isNone && r.imports.isEmpty && r.rest == [t]) &&
    (checkedHeader xs).isNone

#guard unmatched x (version x invalid)
#guard unmatched x (version x (.bnode "v"))
#guard unmatched y (version y (.iri b))
#guard unmatched x (version y (.iri b))
#guard unmatched x (imp y (.iri c))
#guard unmatched y (imp y invalid)
#guard unmatched x (imp x (.bnode "target"))
#guard (extractHeader [typing x, version x (.iri b), version x invalid]).any
    (fun r => r.version == some b && r.rest == [version x invalid])
#guard (checkedHeader [typing x, version x (.iri b), version x invalid]).isNone

-- All IRI imports are matched, including on an anonymous ontology.
#guard (checkedHeader [typing y, imp y (.iri c), imp y (.iri b)]).any
    (fun r => r.imports.contains b && r.imports.contains c && r.rest.isEmpty)
#guard (checkedHeader [typing x, imp x (.iri c), note, typing x, imp x (.iri c)]).any
    (fun r => r.imports.contains c && r.rest == [note])

theorem same_result (a b : Triple) (xs : List Triple) :
    (checkedHeader (a :: b :: a :: xs)).map HeaderResult.denote =
      (checkedHeader (b :: a :: xs)).map HeaderResult.denote := by
  apply checkedHeader_congr
  apply GraphDen.ext
  intro t
  simp
  grind

theorem reordered {xs ys : List Triple} (p : xs.Perm ys) :
    (extractHeader xs).map HeaderResult.denote = (extractHeader ys).map HeaderResult.denote :=
  extractHeader_congr (GraphDen.ofList_perm p)

theorem no_anonymous_version {xs : List Triple} {r : HeaderResult} {name : BNodeId} {o : Term}
    (he : checkedHeader xs = some r) (mem : (⟨.bnode name, owlVersionIRI, o⟩ : Triple) ∈ xs) :
    False := by
  have ok := (checkedHeader_iff xs r.header).mp ⟨r, he, rfl⟩
  obtain ⟨node, i, _, hv⟩ := ok.version_target mem
  have versioned := ok.1.1.valid_version (by rw [hv]; simp)
  simp [Header.iri, ← node] at versioned

#print axioms same_result
#print axioms reordered
#print axioms no_anonymous_version

end L4Factoidal.OWL.Mapping.HeaderTests
