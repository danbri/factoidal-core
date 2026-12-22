/-
Changing names in a model of OWL 2 RDF-Based Semantics (2012), §§4–5.

A sufficient construction for graphs without literals. Keep the RDF,
RDFS, OWL and XSD namespaces and supplied datatype and facet names
fixed, with one optional exception. The name rdf:first can denote
the empty object property when it is no datatype or active facet. The new
vocabulary can include every valid IRI. Retain only typed literals
whose datatypes are mapped, which still covers the corrected RDF 2004
requirements. This avoids introducing a new datatype alias for a
literal whose interpretation previously depended on its name being
outside the vocabulary.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Rename
open L4Factoidal.RDF Spec2004 RL

def starts (u : WfIri) (ns : String) : Bool :=
  let bs := ns.toByteArray.data.toList
  u.val.toByteArray.data.toList.take bs.length == bs

/-- Conservatively keep entire namespaces, including rdf:_n. Other
IRIs on the same W3C host can still be assigned freely. -/
def keep (u : WfIri) : Bool :=
  starts u rdfNamespace || starts u "http://www.w3.org/2002/07/owl#" ||
  starts u "http://www.w3.org/2000/01/rdf-schema#" ||
  starts u "http://www.w3.org/2001/XMLSchema#"

structure Change where
  names : WfIri → WfIri
  dropFirst : Bool

def target (f : Change) (u : WfIri) : WfIri :=
  if keep u then
    (if u = rdfFirst then (if f.dropFirst then owlBottomObjectProperty else u) else u)
  else f.names u

def protectedName (u : WfIri) : Bool := keep u && u != rdfFirst

theorem fixed_target (f : Change) {u : WfIri} (h : protectedName u = true) :
    target f u = u := by
  simp only [protectedName,Bool.and_eq_true,bne_iff_ne] at h
  rw [target,if_pos h.1,if_neg h.2]

abbrev rename (i : RDF.Interp) (f : Change) : RDF.Interp :=
  { i with iIri := fun u => i.iIri (target f u) }

variable {A : Type} {i : RDF.Interp} {p : Parameters i} {f : Change}

abbrev assign (l : Assignment i) (f : Change) : Assignment (rename i f) :=
  ⟨l.plain,l.typed⟩

def vocab (D : Rdf2004.Specification A) (v : Vocabulary) : Vocabulary :=
  ⟨D.syntaxRules.Reference, v.plain, fun t => v.typed t ∧ ∃ d, D.data.entry t.datatype = some d⟩

def Fixes (D : Rdf2004.Specification A) (f : Change) : Prop :=
  ∀ u d, D.data.entry u = some d → target f u = u

/-- Only nonempty lists can exercise Table 5.7 at a facet name.
With no such lists, it suffices to protect the facets of D itself. -/
def Stable (p : Parameters i) (f : Change) : Prop :=
  f.dropFirst = false → ∀ d u x, p.facets.space d u x → target f u = u

def FixesFacets (D : Rdf2004.Specification A) (f : Change) : Prop :=
  ∀ u d, D.map u = some d → ∀ w v, d.facet w v → target f w = w

def tuple (f : Change) (t : RestrictionTables.TupleExtension i) :
    RestrictionTables.TupleExtension (rename i f) :=
  ⟨t.member,t.unary⟩

def params (_ok : Stable p f) : Parameters (rename i f) where
  numbers := ⟨p.numbers.value,p.numbers.distinct,p.numbers.extension⟩
  tuples := p.tuples.map (tuple f)
  facets := {
    space := fun d u y => p.facets.space d u y ∧ target f u = u
    values := p.facets.values
    subset := fun d u v x h => p.facets.subset d u v x h.1
    coherent := by
      intro d u w y hu hw eq
      change i.iIri (target f u) = i.iIri (target f w) at eq
      rw [hu.2,hw.2] at eq
      exact p.facets.coherent d u w y hu.1 hw.1 eq
  }

def EmptyBottom (i : RDF.Interp) : Prop :=
  ∀ x y, ¬ i.iext (i.iIri owlBottomObjectProperty) x y

/-- No new reading is introduced. Only the empty sequence survives
if rdf:first is assigned the empty object property. -/
theorem seq (f : Change) (bottom : EmptyBottom i) (s : i.idom) (xs : List i.idom) :
    SeqIs (rename i f) s xs → SeqIs i s xs := by
  rcases f with ⟨g,_ | _⟩
  · induction xs generalizing s with
    | nil => exact id
    | cons x xs ih =>
      rintro ⟨l,first,rest,read⟩
      exact ⟨l,first,rest,ih l read⟩
  · cases xs with
    | nil => exact id
    | cons x xs =>
      rintro ⟨_,first,_⟩
      exact (bottom s x first).elim

#print axioms seq
end L4Factoidal.OWL.RdfBased.Rename
