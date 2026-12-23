/-
Finite presentations of the Table 1 fragment in MappingForwardLists.
Each row receives its own supply of labels for all positions. Only the
existence proof depends on this choice of labels.
-/
import L4Factoidal.OWL.MappingForwardLists
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.Mapping.ForwardLists.Check
open L4Factoidal.RDF Spec2004 Struct

def rows (o : Ontology) : List Row := o.axioms.filterMap row

/-- Representation.
Says: membership in the enumeration represents the set of recognised rows.
Does not say: the enumeration has no repetitions. -/
theorem mem {k : Row} {o : Ontology} : k ∈ rows o ↔ Has o.written k :=
  List.mem_filterMap

def supported (o : Ontology) : Bool :=
  o.iri.isNone && o.versionIri.isNone && o.imports.isEmpty && o.annotations.isEmpty &&
  o.axioms.all fun a => (row a).isSome

/-- Domain check.
Says: a positive test characterises the whole document fragment.
Does not say: the document meets all OWL 2 DL conditions. -/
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

private def label (i n : Nat) : BNodeId :=
  String.ofList (List.replicate (i + 1) 'r' ++ List.replicate (n + 1) 's')

private theorem label_injective {i j n m : Nat} (eq : label i n = label j m) :
    i = j ∧ n = m := by
  have chars := String.ofList_injective eq
  have rowEq := congrArg (List.count 'r') chars
  have posEq := congrArg (List.count 's') chars
  simp [List.count_replicate] at rowEq posEq
  exact ⟨rowEq,posEq⟩

/-- The first occurrence of each row determines its number. A separate
position index distinguishes even equal values in a single sequence. -/
def names (o : Ontology) : Names o.written where
  header := "h"
  cell k n := label ((rows o).idxOf k) n
  separate k _ n _ := by
    intro eq
    have len := congrArg String.length eq
    simp only [label,String.length_ofList,List.length_append,List.length_replicate] at len
    change _ = 1 at len
    omega
  fresh k j hk hj n m _ _ eq := by
    obtain ⟨index,pos⟩ := label_injective eq
    refine ⟨?_,pos⟩
    have lk := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem.mpr hk))
    have lj := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem.mpr hj))
    rw [← lk,← lj]
    simp only [index]

/-- Existence.
Says: each supported finite document admits a translation with fresh cells.
Does not say: any particular blank-node spelling is required. -/
theorem exists_map {o : Ontology} (ok : supported o = true) :
    ∃ g, Maps o.written g := ⟨_,scope.mp ok,names o,rfl⟩

/-- Compare sets of rows. The literal positions inside each row remain ordered. -/
def sameRows (o u : Ontology) : Bool :=
  supported o && supported u && (rows o).all (rows u).contains && (rows u).all (rows o).contains

/-- Refinement.
Says: a successful comparison preserves the full set of translated graphs.
Does not say: this test decides semantic equivalence. -/
theorem sameRows_sound {o u : Ontology} (ok : sameRows o u = true) (g : Graph2004) :
    Maps o.written g ↔ Maps u.written g := by
  simp only [sameRows,Bool.and_eq_true,scope,List.all_eq_true,List.contains_iff_mem,mem] at ok
  obtain ⟨⟨⟨a,b⟩,left⟩,right⟩ := ok
  exact maps_congr a b (fun k => ⟨left k,right k⟩) g

#print axioms mem
#print axioms scope
#print axioms exists_map
#print axioms sameRows_sound
end L4Factoidal.OWL.Mapping.ForwardLists.Check
