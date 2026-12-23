/-
Finite presentation of the §2.1 Table 1 fragment in MappingForwardData.
The index is used only to provide a witness of fresh blank nodes. The
semantic results quantify over every allocation.
-/
import L4Factoidal.OWL.MappingForwardData
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.Mapping.ForwardData.Check
open L4Factoidal.RDF Spec2004 Struct

def rows (o : Ontology) : List Row := o.axioms.filterMap row

/-- Representation.
Says: List membership records exactly the recognised mapping rows.
Does not say: Every axiom has a row. -/
theorem mem {k : Row} {o : Ontology} : k ∈ rows o ↔ Has o.written k :=
  List.mem_filterMap

def supported (o : Ontology) : Bool :=
  o.iri.isNone && o.versionIri.isNone && o.imports.isEmpty && o.annotations.isEmpty &&
  o.axioms.all fun a => (row a).isSome

/-- Domain check.
Says: The whole document belongs to the Table 1 fragment exactly when the
guard succeeds.
Does not say: Every admitted ontology is in OWL 2 DL. -/
theorem scope {o : Ontology} : supported o = true ↔ Scope o.written := by
  simp only [supported,Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff,
    List.all_eq_true,Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨⟨i,v⟩,imp⟩,ann⟩,all⟩
    exact ⟨i,v,by simp [Ontology.written,imp],by simp [Ontology.written,ann],all⟩
  · intro h
    refine ⟨⟨⟨⟨h.anonymous,h.unversioned⟩,?_⟩,?_⟩,h.supported⟩
    · exact List.eq_nil_iff_forall_not_mem.mpr h.standalone
    · exact List.eq_nil_iff_forall_not_mem.mpr h.bare

/-- Any enumeration of a finite set of rows supplies enough names.
The lengths give injectivity regardless of the enumeration order. -/
def names (o : Ontology) : Names o.written where
  header := "h"
  cell k := String.ofList (List.replicate ((rows o).idxOf k + 2) 'r')
  separate k _ := by
    intro eq
    have len := congrArg String.length eq
    rw [String.length_ofList,List.length_replicate] at len
    change _ = 1 at len
    omega
  fresh k j hk hj eq := by
    have len := congrArg String.length eq
    simp only [String.length_ofList,List.length_replicate,Nat.add_right_cancel_iff] at len
    have lk := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem.mpr hk))
    have lj := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem.mpr hj))
    rw [← lk,← lj]
    simp only [len]

/-- Existence.
Says: A supported finite document admits a fresh translation.
Does not say: There is a unique choice of labels. -/
theorem exists_map {o : Ontology} (ok : supported o = true) :
    ∃ g, Maps o.written g := ⟨_,scope.mp ok,names o,rfl⟩

/-- Compare all translated statements of two supported inputs, without
choosing or comparing their generated blank node labels. -/
def sameRows (o u : Ontology) : Bool :=
  supported o && supported u && (rows o).all (rows u).contains && (rows u).all (rows o).contains

/-- Refinement.
Says: Successful comparison preserves the entire family of translated graphs.
Does not say: It decides semantic equivalence. -/
theorem sameRows_sound {o u : Ontology} (ok : sameRows o u = true) (g : Graph2004) :
    Maps o.written g ↔ Maps u.written g := by
  simp only [sameRows,Bool.and_eq_true,scope,List.all_eq_true,List.contains_iff_mem,mem] at ok
  obtain ⟨⟨⟨a,b⟩,left⟩,right⟩ := ok
  exact maps_congr a b (fun k => ⟨left k,right k⟩) g

#print axioms sameRows_sound
#print axioms mem
#print axioms scope
#print axioms exists_map
end L4Factoidal.OWL.Mapping.ForwardData.Check
