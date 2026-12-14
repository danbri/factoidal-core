/-
Controls for the finite OWL 2 Mapping §3.1.1 include client.
Compare output presentations by membership in both directions.
-/
import L4Factoidal.OWL.MappingIncludeCheck

namespace L4Factoidal.OWL.Mapping.Include.CheckTests
open L4Factoidal.RDF

private def a : WfIri := ⟨"urn:a", rfl⟩
private def b : WfIri := ⟨"urn:b", rfl⟩
private def root : Subject := .iri ⟨"urn:root", rfl⟩
private def other : Subject := .bnode "x"
private def header (x : Subject) : Triple := ⟨x,rdfType,.iri owlOntology⟩
private def link (x : Subject) (i : WfIri) : Triple := ⟨x,owlImports,.iri i⟩
private def label : Triple := ⟨root,rdfsLabel,.iri b⟩
private def base := [header root, link root a]
private def missing : WfIri → Option (List Triple) := fun _ => none

private def agrees (fetch : WfIri → Option (List Triple)) (fuel : Nat)
    (xs ys : List Triple) : Bool :=
  match expand fetch fuel xs with
  | none => false
  | some r => r.val.all ys.contains && ys.all r.val.contains

private theorem agrees_sound {fetch : WfIri → Option (List Triple)} {fuel : Nat}
    {xs ys : List Triple} (ok : agrees fetch fuel xs ys = true) :
    Includes (den fetch) (.ofList xs) (.ofList ys) := by
  unfold agrees at ok
  split at ok
  · contradiction
  · rename_i r _
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ok
    have same : GraphDen.ofList r.val = .ofList ys :=
      GraphDen.ofList_eq_iff.mpr (fun t => ⟨ok.1 t,ok.2 t⟩)
    rw [← same]
    exact r.property

-- A bare edge, a header on the wrong node and a non-IRI target
-- generate no request. Even a failed retrieval consumes one step.
#guard agrees missing 0 [] []
#guard agrees missing 0 [link root a] [link root a]
#guard agrees missing 0 [link root a, header other] [header other, link root a]
private def bogus : Triple := ⟨root,owlImports,.bnode "x"⟩
#guard agrees missing 0 [header root,bogus] [bogus,header root]
#guard (expand missing 0 base).isNone
#guard agrees missing 1 base base
#guard agrees missing 1 (base ++ base) base
theorem failed_retrieval : Includes (den missing) (.ofList base) (.ofList base) :=
  agrees_sound (fuel := 1) rfl

-- The same target requested by two subjects requires two visits.
private def shared := base ++ [header other, link other a]
#guard (expand missing 1 shared).isNone
#guard agrees missing 2 shared shared
#guard agrees (fun _ => some []) 2 shared [header root,header other]

-- A fetched header prevents inclusion even if it is nonunique.
private def imported : WfIri → Option (List Triple) :=
  fun _ => some [label,header other,header root,link root b]
#guard agrees imported 1 base base
#guard agrees imported 1 (base.reverse ++ base) base
theorem two_headers : Includes (den imported) (.ofList base) (.ofList base) :=
  agrees_sound (fuel := 1) rfl

-- Remove every copy of the triggering edge after the merge.
private def repeated : WfIri → Option (List Triple) :=
  fun _ => some [link root a,label,label,link root a]
#guard agrees repeated 1 (base ++ base) [header root,label]

-- A new pair in a headerless document is considered immediately.
-- Its successor can reintroduce an already visited pair.
private def cycle : WfIri → Option (List Triple) :=
  fun i => some (if i = a then [link root b] else [link root a])
#guard (expand cycle 1 base).isNone
#guard agrees cycle 2 base base
#guard agrees cycle 8 base base

private def chain : WfIri → Option (List Triple) :=
  fun i => if i = a then some [label, link root b] else none
#guard (expand chain 1 base).isNone
#guard agrees chain 2 base [header root,label,link root b]

-- A copied self-loop keeps its internal identity, but cannot use
-- the requesting blank node. The imported spelling alone creates no
-- new pair on the requesting ontology.
private def loop (u : BNodeId) : Triple := ⟨.bnode u,rdfsLabel,.bnode u⟩
private def localBase := [header other,link other a]
private def source := [loop "x",link other b]
private def renamed := header other :: freshCopy localBase source
#guard agrees (fun _ => some source) 1 localBase renamed
#guard !agrees (fun _ => some source) 1 localBase (header other :: source)

#print axioms agrees_sound
#print axioms failed_retrieval
#print axioms two_headers

end L4Factoidal.OWL.Mapping.Include.CheckTests
