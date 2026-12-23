import L4Factoidal.OWL.VersionCheck

namespace L4Factoidal.OWL.VersionCheck.Tests
open Struct Struct.DL L4Factoidal.RDF

private def name : WfIri := ⟨"urn:example:ontology",rfl⟩
private def v1 : WfIri := ⟨"urn:example:ontology:1",rfl⟩
private def v2 : WfIri := ⟨"urn:example:ontology:2",rfl⟩
private def incompatible : WfIri := ⟨Profiles.nsOwl ++ "incompatibleWith",rfl⟩
private def first : Ontology := { iri := some name, versionIri := some v1 }
private def next : Ontology := { first with versionIri := some v2 }
private def bare : Ontology := { iri := some name }
private def docs (a b : Ontology) : Bool → Ontology
  | false => a
  | true => b

private def report (a b : Ontology) : Bool × Bool :=
  (unique [false,true] (docs a b),compatible [false,true] (docs a b))

-- Distinct anonymous ontologies and two visits to one named ontology.
#guard report {} {} == (true,true)
#guard unique [false,false] (docs first first)
#guard compatible [false,false] (docs first next)

-- Distinct identities with equal names and versions violate §3.1.
-- Different versions of the same ontology violate §3.4 instead.
example : report first first = (false,true) := by decide +kernel
example : report first next = (true,false) := by decide +kernel
#guard report bare bare == (false,true)
#guard report bare first == (true,false)
#guard report first { iri := some v2, versionIri := some v1 } == (true,true)

private def excludes (i : WfIri) : Ontology :=
  { annotations := [.mk [] incompatible (.iri i)] }

-- A single directed annotation can identify either the ontology
-- or its version. Its subject may itself be the referenced ontology.
example : report first (excludes v1) = (true,false) := by decide +kernel
#guard report (excludes name) first == (true,false)
#guard report (excludes v1) next == (true,true)
#guard !compatible [false] (fun _ => { first with annotations := (excludes name).annotations })

-- Only an IRI value on a direct ontology annotation is operative.
-- An annotation on that annotation may coexist with it.
private def note := Annotation.mk [] name (.iri v1)
#guard report first { annotations := [.mk [note] incompatible (.iri name)] } == (true,false)
#guard report first { annotations := [.mk (excludes name).annotations name (.iri v1)] } == (true,true)
#guard report first { annotations := [.mk [] incompatible (.lit ⟨⟨name.val,xsdString,none,none⟩,rfl⟩)] }
  == (true,true)
#guard report first { axioms := [.declaration (excludes name).annotations .cls v1] } == (true,true)

theorem presentation {Id : Type} [DecidableEq Id] {F : Family Id} {root : Id}
    {ks ls : List Id} {d : Id → Ontology}
    (reach : ∀ i, i ∈ ks ↔ Imports.Closure F.edge root i)
    (source : ∀ i ∈ ks, (d i).written = F.doc i)
    (same : ∀ i, i ∈ ks ↔ i ∈ ls) :
    unique ks d = unique ls d ∧ compatible ks d = compatible ls d := by
  have reach' := fun i => (same i).symm.trans (reach i)
  have source' := fun i h => source i ((same i).mpr h)
  exact ⟨Bool.eq_iff_iff.mpr ((unique_iff reach source).trans (unique_iff reach' source').symm),
    Bool.eq_iff_iff.mpr ((compatible_iff reach source).trans (compatible_iff reach' source').symm)⟩

#print axioms presentation
end L4Factoidal.OWL.VersionCheck.Tests
