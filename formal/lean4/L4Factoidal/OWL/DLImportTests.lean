/-
Controls for OWL 2 Structural Specification §§3.1, 3.4, 5 and 11.
The examples exercise the typed conditions without a parser.
-/
import L4Factoidal.OWL.DLImports

namespace L4Factoidal.OWL.Struct.DL.ImportTests
open Structural Imports L4Factoidal.RDF

variable {Id V : Type} {ax : AxiomId → Prop} {D : DS.DatatypeMap V}

theorem empty_closure (empty : ∀ a, ¬ ax a) : ClosureConditions ax := by
  have unused : ∀ k i, ¬ Occurs ax k i := fun _ _ ⟨_, ha, _⟩ => empty _ ha
  have builtin : ∀ k i, Declared ax k i → Builtin k i := by
    rintro _ _ (h | ⟨_, h⟩)
    · exact h
    · exact (empty _ h).elim
  refine ⟨fun k i h => (unused k i h).elim, ?_, ?_⟩
  · exact ⟨fun k i _ h => (unused k i h).elim,
      fun _ _ _ _ _ hk hl => (builtin _ _ hk).disjoint (builtin _ _ hl),
      fun _ hc hd => by cases (builtin _ _ hc).disjoint (builtin _ _ hd)⟩
  · refine ⟨fun _ h => (empty _ h).elim, ?_, fun _ h => (empty _ h).elim,
      regular_of_no_comparisons (fun _ _ ⟨_, _, ha, _⟩ => empty _ ha), ?_⟩
    · exact ⟨fun d h => (unused .datatype d h).elim, fun _ _ => False,
        fun _ _ h => h.elim, fun _ h => h, fun _ _ _ h => h.elim,
        fun _ _ ⟨_, _, ha, _⟩ => (empty _ ha).elim⟩
    · exact ⟨fun _ h => (empty _ h).elim,
        fun _ _ ⟨_, ha, _⟩ => (empty _ ha).elim,
        fun _ _ _ _ ⟨ha, _⟩ => (empty _ ha).elim,
        fun x => ⟨x, .refl, fun _ _ ⟨ha, _⟩ => (empty _ ha).elim⟩⟩

private def link (i : Bool) : WfIri :=
  if i then ⟨"urn:one", rfl⟩ else ⟨"urn:two", rfl⟩

private def source (i : Bool) : Source where
  iri := none
  versionIri := none
  annotations _ := False
  imports x := x = link (!i)
  axioms _ := False

private def pair (loaded : Bool) : Family Bool where
  doc := source
  resolve x := if loaded then some (x == link true) else none
  apart := fun _ _ _ _ _ h => False.elim h

/-- The same pair of source documents can be mutually imported.
An empty axiom set requires no individual, property or class usage. -/
theorem cycle (mapNames : D.names = StandardDatatype) (root : Bool) :
    (pair true).Conditions D root := by
  refine ⟨mapNames, fun o _ => ?_⟩
  constructor
  · rintro _ (rfl : (pair true).doc o |>.imports _)
    exact ⟨_, rfl⟩
  · exact ⟨⟨by simp [OntologyDen.validHeader, pair, source], by simp [pair, source],
                by simp [pair, source]⟩, fun _ h => False.elim h, fun _ h => False.elim h,
           fun _ h => False.elim h, fun _ h => False.elim h⟩
  · apply empty_closure
    rintro _ ⟨a, ⟨_, _, h⟩, _⟩
    exact h

theorem both_reachable (i : Bool) : Closure (pair true).edge i (!i) := by
  refine .step (.self) ⟨link (!i), rfl, ?_⟩
  cases i <;> decide

/-- The empty axiom set alone would give a false positive for
this import if an unresolved IRI were silently discarded. -/
theorem unresolved (root : Bool) : ¬ (pair false).Conditions D root := by
  intro ok
  obtain ⟨_, resolved, _⟩ := ok.requires_import .self (i := link (!root)) rfl
  contradiction

theorem reserved_unknown : Reserved ⟨Profiles.nsOwl ++ "SomeFutureTerm", rfl⟩ :=
  ⟨Profiles.nsOwl, by simp, "SomeFutureTerm", rfl⟩

theorem wrong_kind : ¬ Permitted .objectProperty DS.thing := by
  intro ok
  have built := ok ⟨Profiles.nsOwl, by simp, "Thing", rfl⟩
  cases Builtin.disjoint (k := .cls) (i := DS.thing) (.inl rfl) built

theorem version_only (i : WfIri) :
    ¬ Header { source false with versionIri := some i } := by
  intro ok
  obtain ⟨_, h⟩ := ok.version_requires_iri rfl
  contradiction

theorem incompatible (i p : WfIri) (tag : p.val = Profiles.nsOwl ++ "incompatibleWith") :
    ConflictingVersions { source false with annotations := fun a => a = .mk [] p (.iri i) }
      { source true with iri := some i } :=
  .inr ⟨[], p, i, rfl, tag, .inl rfl⟩

/-- A collision of anonymous labels across sources cannot be supplied
as an already separated family. -/
theorem fresh_labels {F : Family Id} {o p : Id} {c d : ClassExpr} {b : String}
    (left : (F.doc o).axioms (.classAssertion [] c (.anon b)))
    (right : (F.doc p).axioms (.classAssertion [] d (.anon b))) : o = p :=
  F.apart o p _ _ b left right (.inr (.inr rfl)) (.inr (.inr rfl))

#print axioms empty_closure
#print axioms cycle
#print axioms both_reachable
#print axioms unresolved
#print axioms wrong_kind
#print axioms fresh_labels
end L4Factoidal.OWL.Struct.DL.ImportTests
