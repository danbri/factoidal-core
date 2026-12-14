/-
OWL 2 Mapping to RDF Graphs, second edition, §3.1.2, Table 7.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
-/
import L4Factoidal.OWL.MappingDeclarationCheck
import L4Factoidal.OWL.MappingReificationCheck

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

private def entityKinds : List EntityKind :=
  [.cls, .datatype, .objectProperty, .dataProperty, .annotationProperty, .namedIndividual]

private theorem mem_entityKinds (k : EntityKind) : k ∈ entityKinds := by
  cases k <;> decide

private def entries (i : WfIri) (test : EntityKind → Bool) : List (EntityKind × WfIri) :=
  (entityKinds.filter test).map fun k => (k, i)

private theorem mem_entries (k : EntityKind) (i j : WfIri) (test : EntityKind → Bool) :
    (k, i) ∈ entries j test ↔ j = i ∧ test k = true := by
  simp [entries, mem_entityKinds]
  constructor
  · rintro ⟨_, ok, rfl, eq⟩
    exact ⟨eq, ok⟩
  · exact fun ⟨eq, ok⟩ => ⟨k, ok, rfl, eq⟩

-- Read ordinary types directly. Only an annotatedSource edge needs a
-- graph lookup to check that a complete declaration is present.
private def entriesAt (xs : List Triple) : Triple → List (EntityKind × WfIri)
  | ⟨.iri i, p, o⟩ =>
    if p = rdfType then entries i fun k => o == .iri (declarationType k) else []
  | ⟨.bnode _, p, .iri i⟩ =>
    if p = owlAnnotatedSource then entries i fun k => decl xs k i else []
  | _ => []

/-- Enumerate the local declarations on the graph *after* Tables 5 and 6.
Imported and implicit declarations enter separately at Table 9. -/
def declarations (xs : List Triple) : List (EntityKind × WfIri) :=
  (xs.flatMap (entriesAt xs)).eraseDups

theorem declarations_eq (xs : List Triple) :
    ofDeclarations (declarations xs) = Decl (.ofList xs) := by
  funext k i
  apply propext
  simp only [ofDeclarations, declarations, List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s, p, o⟩, mem, entry⟩
    cases s with
    | iri j =>
      simp [entriesAt, mem_entries] at entry
      obtain ⟨rfl, rfl, rfl⟩ := entry
      exact .inl mem
    | bnode b =>
      cases o <;> simp [entriesAt, mem_entries, decl_iff] at entry
      obtain ⟨_, rfl, ok⟩ := entry
      exact ok
  · intro ok
    rcases ok with direct | ⟨b, reif⟩
    · exact ⟨_, direct, by simp [typeTriple, entriesAt, mem_entries]⟩
    · exact ⟨_, ((reifiedDeclaration_iff ..).mp reif).2.1, by
        simp [entriesAt, mem_entries, decl_iff]
        exact .inr ⟨b, reif⟩⟩

theorem declarations_nodup (xs : List Triple) : (declarations xs).Nodup :=
  eraseDups_nodup _

theorem declarations_perm {xs ys : List Triple} (same : GraphDen.ofList xs = .ofList ys) :
    (declarations xs).Perm (declarations ys) := by
  apply (List.perm_ext_iff_of_nodup (declarations_nodup xs) (declarations_nodup ys)).mpr
  rintro ⟨k, i⟩
  change ofDeclarations (declarations xs) k i ↔ ofDeclarations (declarations ys) k i
  rw [declarations_eq, declarations_eq, same]

#print axioms declarations_eq
#print axioms declarations_nodup
#print axioms declarations_perm

end L4Factoidal.OWL.Mapping
