/-
OWL 2 Structural Specification §§3, 3.4, 5.6.2, 5.8 and 11
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
OWL 2 Direct Semantics §§2.3.7 and 2.4
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Resolved structural objects only. The caller chooses the meaning of a
document IRI for this family, including redirects. A missing resolution
is explicit. Axiom sets have already been standardised apart. The proof
of separation uses the actual anonymous occurrences of written axioms.
-/
import L4Factoidal.OWL.StructuralConditions
import L4Factoidal.OWL.AnonymousScope
import L4Factoidal.OWL.DirectImportsModel

namespace L4Factoidal.OWL.Struct.DL
open Structural Imports L4Factoidal.RDF

structure Family (Id : Type) where
  doc : Id → Source
  resolve : WfIri → Option Id
  apart : Apart uses (fun i => (doc i).axioms)

namespace Family
variable {Id V : Type} (F : Family Id)

def edge := Directly F.doc (fun i j => F.resolve i = some j)

def axiomSet (o : Id) : DS.Ontology :=
  axiomClosure F.edge o (fun i => (F.doc i).axioms) uses F.apart

def identities (o : Id) : AxiomId → Prop := image axiomId (F.axiomSet o)

/-- The source-local conditions and the conditions on the complete
axiom closure of that source have different arguments. -/
structure AtSource (standard : DS.DatatypeMap V) (o : Id) : Prop where
  resolved : ∀ i, (F.doc o).imports i → ∃ p, F.resolve i = some p
  source : SourceConditions standard (F.doc o)
  closure : ClosureConditions (F.identities o)

/-- Apply the requirements also to each imported ontology, including
in a cycle. This cannot be replaced by checking only the merged root.
The reference map must have exactly the names of §4. Correctness of
its actual lexical spaces, values and facet meanings is a premise of
using it as the OWL 2 map. -/
structure Conditions (standard : DS.DatatypeMap V) (root : Id) : Prop where
  names : standard.names = StandardDatatype
  sources : ∀ o, Closure F.edge root o → F.AtSource standard o

/-- A separate SHOULD condition from §3.4, never a premise for the
logical truth of an axiom. -/
def Compatible (root : Id) : Prop :=
  ∀ o p, Closure F.edge root o → Closure F.edge root p →
    ¬ ConflictingVersions (F.doc o) (F.doc p)

variable {F} {standard : DS.DatatypeMap V} {root o : Id}

theorem Conditions.atRoot (h : F.Conditions standard root) : F.AtSource standard root :=
  h.sources root .self

theorem Conditions.imported (h : F.Conditions standard root) (path : Closure F.edge root o) :
    F.Conditions standard o := by
  refine ⟨h.names, fun p hp => h.sources p ?_⟩
  induction hp with
  | self => exact path
  | step _ e ih => exact .step ih e

theorem Conditions.requires_import (h : F.Conditions standard root)
    (path : Closure F.edge root o) {i : WfIri} (decl : (F.doc o).imports i) :
    ∃ p, F.resolve i = some p ∧ F.Conditions standard p := by
  obtain ⟨p, resolved⟩ := (h.sources _ path).resolved i decl
  exact ⟨p, resolved, h.imported (.step path ⟨i, decl, resolved⟩)⟩

theorem Conditions.scope (h : F.Conditions standard root) :
    ∀ a, F.axiomSet root a → DS.Scope.axiom (allNames standard) a := by
  rintro a ⟨o, path, ha⟩
  exact (h.sources o path).source.logical a ha

/-- The axiom set for model theory is independent of syntactic
validity. The chosen Direct Semantics vocabulary can be smaller than
allNames. In either case it must cover the logical inputs. -/
theorem model_iff {D : DS.DatatypeMap V} {v : DS.Vocabulary D} {Obj Data : Type}
    (F : Family Id) (root : Id) (I : DS.Interpretation v Obj Data)
    (scope : ∀ a, F.axiomSet root a → DS.Scope.axiom v a) :
    I.modelIds (F.identities root) ↔
      I.ModelsImports F.edge root (fun i => (F.doc i).axioms) := by
  apply I.modelIds_axiomClosure_iff F.edge root _ F.apart
  intro o path a ha
  exact scope_uses (scope a ⟨o, path, ha⟩)

/-- No recursion bound is implicit in the requirement on direct
imports. A closed family of sources with the required properties
witnesses it, even when the import relation contains cycles. -/
theorem conditions_iff (F : Family Id) (standard : DS.DatatypeMap V) (root : Id) :
    F.Conditions standard root ↔ standard.names = StandardDatatype ∧
      ∃ S : Id → Prop, S root ∧ ∀ o, S o →
        F.AtSource standard o ∧ ∀ p, F.edge o p → S p := by
  constructor
  · intro h
    exact ⟨h.names, Closure F.edge root, .self, fun o path =>
      ⟨h.sources _ path, fun _ e => .step path e⟩⟩
  · rintro ⟨names, S, start, closed⟩
    refine ⟨names, fun o path => (closed o ?_).1⟩
    exact least start (fun i j h e => (closed i h).2 j e) o path

/-- The imported source and importer share a model, including the
interpretation of named individuals. Restricting a global witness
to a subset needs no assumptions about vocabulary coverage. -/
theorem imported_model {D : DS.DatatypeMap V} {v : DS.Vocabulary D} {Obj Data : Type}
    {I : DS.Interpretation v Obj Data} (h : I.modelIds (F.identities root))
    (path : Closure F.edge root o) :
    I.modelIds (F.identities o) := by
  apply (I.modelIds_image _).mpr
  apply I.model_subset ((I.modelIds_image _).mp h)
  rintro a ⟨i, reach, ha⟩
  have trans : Closure F.edge root i :=
    least path (fun _ _ p e => Closure.step p e) i reach
  exact ⟨i, trans, ha⟩

#print axioms Conditions.imported
#print axioms Conditions.requires_import
#print axioms model_iff
#print axioms conditions_iff
#print axioms imported_model
end Family
end L4Factoidal.OWL.Struct.DL
