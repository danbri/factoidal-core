/-
RDF Semantics, 10 February 2004, §§3.1 and 4.1.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

The lower bounds certify the finite rows of both axiom tables,
including rdf:XMLLiteral at its new datatype resource. The ordinal
container vocabulary is handled separately for all positive indices.
These ground conditions are independent of literal assignments.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF Spec2004 L4Factoidal.RDFS

variable {M : Family}

/-- Use two points to obtain a closed term for each projection. The
tag_name proof makes the choice of carrier and spaces irrelevant. -/
private def coordinate (u : WfIri) : Point :=
  let sampleFamily : Family :=
    ⟨Bool, fun _ _ => True, fun _ => ⟨false,true,trivial,trivial,by decide⟩⟩
  tag (name (M := sampleFamily) u)

private theorem tag_name (u : WfIri) : tag (name (M := M) u) = coordinate u := by
  unfold coordinate name
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- Predicates in these tables have indices 0 through 4. -/
private def row (x r y : Point) : Bool :=
  if h : r.val ≤ 4 then bit (lowerBound ⟨r.val,by omega⟩) x y else false

private def fixedRow (r : WfIri × WfIri × WfIri) : Bool :=
  row (coordinate r.1) (coordinate r.2.1) (coordinate r.2.2)

private theorem rdfFixed : rdfRows.all fixedRow = true := by decide +kernel
private theorem rdfsFixed : rdfsRows.all fixedRow = true := by decide +kernel

variable (lit : WfLiteral → U M)

private theorem of_row (x r y : U M) (h : row (tag x) (tag r) (tag y) = true) :
    (model M lit).iext r x y := by
  unfold row at h
  split at h
  · rename_i hk
    let p : Pred := ⟨(tag r).val,by omega⟩
    have unique : ∀ i : Point, i.val ≤ 4 → dup i = false := by decide +kernel
    have coord : tag r = pp p := by
      apply Fin.ext
      rw [pp_val,if_pos (show p.val < 25 from Nat.lt_of_le_of_lt hk (by decide))]
    have eq : r = prop p := pin coord (unique (tag r) hk)
    rw [eq, prop_edge]
    exact edge_lower h
  · contradiction

private theorem of_fixed {s p o : WfIri} (h : fixedRow (s,p,o) = true) :
    (model M lit).iext (name p) (name s) (name o) := by
  apply of_row
  rw [tag_name, tag_name, tag_name]
  exact h

theorem rdf_rows : GraphDen.Satisfies (model M lit) rdfAxioms := by
  refine ⟨fun _ => nil,?_⟩
  intro t hit
  obtain ⟨s,p,o,rfl,_⟩ := rdfAxioms_over hit
  change (model M lit).iext (name p) (name s) (name o)
  rcases (mem_rdfAxioms s p o).mp hit with fixed | ⟨idx,rfl,rfl⟩
  · exact of_fixed lit (List.all_eq_true.mp rdfFixed (s,p,o) fixed)
  · rw [member_name idx]
    apply of_row
    rw [tag_prop, tag_name, tag_name]
    decide +kernel

theorem rdfs_rows : GraphDen.Satisfies (model M lit) rdfsAxioms := by
  refine ⟨fun _ => nil,?_⟩
  intro t hit
  obtain ⟨s,p,o,rfl,_⟩ := rdfsAxioms_over hit
  change (model M lit).iext (name p) (name s) (name o)
  rcases (mem_rdfsAxioms s p o).mp hit with fixed | ⟨idx,other⟩
  · exact of_fixed lit (List.all_eq_true.mp rdfsFixed (s,p,o) fixed)
  · rw [member_name idx]
    rcases other with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      apply of_row <;> rw [tag_prop, tag_name, tag_name] <;> decide +kernel

/-- Every container membership property is the empty property here. -/
theorem container (x : U M) (h : TypeOf (model M lit) x rdfsContainerMembershipProperty) :
    (model M lit).iext ((model M lit).iIri rdfsSubPropertyOf) x ((model M lit).iIri rdfsMember) := by
  have eq : name (M := M) rdfsContainerMembershipProperty = cls 7 := by
    apply pin
    · rw [tag_name, tag_cls]
      decide +kernel
    · rw [tag_name]
      decide +kernel
  change icext (model M lit) x (name rdfsContainerMembershipProperty) at h
  rw [eq, classOf] at h
  have only : ∀ i : Point, Mem (ext 7) i → i = pp 24 := by unfold Mem; decide +kernel
  change (model M lit).iext (name rdfsSubPropertyOf) x (name rdfsMember)
  apply of_row
  rw [only (tag x) h, tag_name, tag_name]
  decide +kernel

#print axioms rdf_rows
#print axioms rdfs_rows
#print axioms container

end L4Factoidal.OWL.RdfBased.Model.Expanded
