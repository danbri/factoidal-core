/-
OWL 2 Structural Specification §§3.1–3.4. The two editions agree
on these document and version conventions.
https://www.w3.org/TR/2009/REC-owl2-syntax-20091027/#Ontology_Documents
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Ontology_Documents

A snapshot describes a published collection. Current versions are
external to OWL's abstract syntax. The series and its publication
history need not be contained in the import closure of any one root.
-/
import L4Factoidal.OWL.StructuralSpec

namespace L4Factoidal.OWL.Struct.Documents
open L4Factoidal.RDF Imports

/-- Keep ontology identities, documents and access IRIs separate.
The document associated with an ontology is a chosen representative.
Other documents may convert to that ontology as well. The access
relation describes public availability before any client redirects. -/
structure Snapshot (Id Doc Ax Ann : Type) where
  source : Id → OntologyDen Ax Ann
  document : Id → Doc
  convert : Doc → Id
  associated : ∀ o, convert (document o) = o
  access : WfIri → Doc → Prop
  locatable : ∀ d, ∃ i, access i d
  current : Id → Prop
  named : ∀ o, current o → ∃ i, (source o).iri = some i
  series : ∀ o i, (source o).iri = some i →
    ∃ c, current c ∧ (source c).iri = some i ∧
      ∀ p, current p → (source p).iri = some i → p = c

namespace Snapshot
variable {Id Doc Ax Ann : Type} (S : Snapshot Id Doc Ax Ann)

/-- §3.2 SHOULD. An unnamed ontology has no designated address.
Even a non-current version with a version IRI has its own address. -/
def Recommended : Prop :=
  ∀ o i, (S.source o).iri = some i →
    ((S.source o).versionIri = none ∨ S.current o → S.access i (S.document o)) ∧
    ∀ v, (S.source o).versionIri = some v → S.access v (S.document o)

/-- §3.3 SHOULD, for previous versions in the published series.
"Solely" refers to public access to the associated document. A
private redirect to a cache does not add a public address. -/
def Archived : Prop :=
  ∀ o i, (S.source o).iri = some i → ¬ S.current o →
    ∀ j, S.access j (S.document o) → (S.source o).versionIri = some j

/-- An extra premise for access regimes with a single result at an
address. No restriction on aliases in the other direction. -/
def SingleValued : Prop := ∀ i d e, S.access i d → S.access i e → d = e

/-- Access followed by document conversion, as in §3.4. -/
def resolves (via : WfIri → Doc → Prop) (i : WfIri) (o : Id) : Prop :=
  ∃ d, via i d ∧ S.convert d = o

def edge (via : WfIri → Doc → Prop) := Directly S.source (S.resolves via)

/-- §3.2 MUST on the result of a redirect. Compare access to the
document itself, before converting it to an ontology. A client can
leave an address unchanged. Equality on the empty set also preserves
unavailability in this model of access. -/
def Preserves (fetch : WfIri → Doc → Prop) (redirect : WfIri → WfIri) : Prop :=
  ∀ i d, fetch (redirect i) d ↔ S.access i d

variable {S} {o p : Id} {i v : WfIri}

theorem current_unique (h : S.current o) (k : S.current p)
    (oi : (S.source o).iri = some i) (pi : (S.source p).iri = some i) : o = p := by
  obtain ⟨_,_,_,only⟩ := S.series o i oi
  exact (only _ h oi).trans (only _ k pi).symm

theorem Archived.has_version (policy : S.Archived)
    (oi : (S.source o).iri = some i) (old : ¬ S.current o) :
    ∃ v, (S.source o).versionIri = some v := by
  obtain ⟨j,hit⟩ := S.locatable (S.document o)
  exact ⟨j,policy o i oi old j hit⟩

theorem Recommended.current_address (policy : S.Recommended)
    (oi : (S.source o).iri = some i) (now : S.current o) :
    S.access i (S.document o) := (policy o i oi).1 (.inr now)

theorem Recommended.current_resolves (policy : S.Recommended)
    (oi : (S.source o).iri = some i) (now : S.current o) :
    S.resolves S.access i o :=
  ⟨_,policy.current_address oi now,S.associated o⟩

/-- §3.1 permits equality of the ontology and version IRIs. That
choice can make §3.2 impossible to maintain after a new release if
only one document is available at the series IRI. -/
theorem Recommended.same_address_current (policy : S.Recommended) (single : S.SingleValued)
    (oi : (S.source o).iri = some i) (vi : (S.source o).versionIri = some i) :
    S.current o := by
  obtain ⟨p,hp,pi,_⟩ := S.series o i oi
  have eq := single i _ _ ((policy o i oi).2 i vi) (policy.current_address pi hp)
  have : o = p := by simpa [S.associated] using congrArg S.convert eq
  exact this.symm ▸ hp

theorem SingleValued.unique {j : Id} (single : S.SingleValued)
    (x : S.resolves S.access i o) (y : S.resolves S.access i j) : o = j := by
  obtain ⟨d,hd,rfl⟩ := x
  obtain ⟨e,he,rfl⟩ := y
  exact congrArg S.convert (single _ _ _ hd he)

/-- Across a change of current version the series address switches
documents. A version-specific address continues to resolve to the
old ontology if its identity and header are retained. Documents
themselves may change between snapshots. -/
theorem replacement {T : Snapshot Id Doc Ax Ann}
    (before : S.Recommended) (after : T.Recommended)
    (prior : S.current o) (now : T.current p) (change : o ≠ p) (single : T.SingleValued)
    (oi : (S.source o).iri = some i) (pi : (T.source p).iri = some i)
    (oi' : (T.source o).iri = some i)
    (vi : (S.source o).versionIri = some v) (vi' : (T.source o).versionIri = some v) :
    S.resolves S.access i o ∧ T.resolves T.access i p ∧
    S.resolves S.access v o ∧ T.resolves T.access v o ∧ ¬ T.resolves T.access i o := by
  exact ⟨before.current_resolves oi prior,after.current_resolves pi now,
    ⟨_,(before o i oi).2 v vi,S.associated _⟩,⟨_,(after o i oi').2 v vi',T.associated _⟩,
    fun old => change (single.unique old (after.current_resolves pi now))⟩

theorem Preserves.closure {fetch : WfIri → Doc → Prop} {redirect : WfIri → WfIri}
    (ok : S.Preserves fetch redirect) :
    Closure (S.edge (fun i => fetch (redirect i))) = Closure (S.edge S.access) := by
  have same : (fun i => fetch (redirect i)) = S.access :=
    funext fun i => funext fun d => propext (ok i d)
  rw [same]

#print axioms current_unique
#print axioms Archived.has_version
#print axioms Recommended.current_address
#print axioms Recommended.current_resolves
#print axioms Recommended.same_address_current
#print axioms SingleValued.unique
#print axioms replacement
#print axioms Preserves.closure
end Snapshot
end L4Factoidal.OWL.Struct.Documents
