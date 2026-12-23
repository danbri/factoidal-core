/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.9–5.10 and 8.1.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The property sequence in an AllDisjointProperties assertion and the
sequence of objects in an AllDifferent conclusion are separate readings.
Only with_sequences uses the additional hypothesis from Table 8.1.
-/
import L4Factoidal.OWL.RdfBased.DataClash
import L4Factoidal.OWL.RdfBased.Comprehension

namespace L4Factoidal.OWL.RdfBased.PropertyGroupWitness
open L4Factoidal.RDF RL

/-- An owl:members assertion with a complete reading of its object.
The witness and the sequence head need not be different resources. -/
def Members (i : RDF.Interp) (kind : WfIri) (xs : List i.idom) : Prop :=
  ∃ z s, icext i z (i.iIri kind) ∧ i.iext (i.iIri owlMembers) z s ∧ SeqIs i s xs

variable {i : RDF.Interp} {ps ys : List i.idom} {x : i.idom}

/-- Table 5.10 supplies the group witness for an existing reading.
The table does not itself supply a head for every sequence. -/
theorem members_iff {kind : WfIri} {P : List i.idom → Prop}
    (condition : RelationTables.SequenceCondition i kind owlMembers P) :
    Members i kind ys ↔ (∃ s, SeqIs i s ys) ∧ P ys := by
  constructor
  · rintro ⟨z,s,typed,link,read⟩
    exact ⟨⟨s,read⟩,(condition s ys read).mp ⟨z,typed,link⟩⟩
  · rintro ⟨⟨s,read⟩,valid⟩
    obtain ⟨z,typed,link⟩ := (condition s ys read).mpr valid
    exact ⟨z,s,typed,link,read⟩

variable (h : RelationTables i)
include h

section Synchronized
variable (group : Members i owlAllDisjointProperties ps)
    (len : ys.length = ps.length)
    (edges : ∀ j : Fin ys.length, i.iext (ps.get (j.cast len)) x (ys.get j))
include group len edges

/-- Every position supplies one pair with the common subject x.
Two equal targets would put that pair in both property extensions. -/
theorem distinct_targets : ys.Nodup :=
  DataClash.targets ((members_iff h.allDisjointProperties).mp group).2 len edges

/-- An exact condition for the conclusion at this interpretation,
including the order of the targets in the requested reading. -/
theorem allDifferent_iff :
    Members i owlAllDifferent ys ↔ ∃ s, SeqIs i s ys := by
  rw [members_iff h.allDifferent,and_iff_left (distinct_targets h group len edges)]

/-- Table 8.1 is an optional hypothesis from the informative appendix.
The normative implication above uses only Table 5.10. -/
theorem with_sequences (seq : Comprehension.Sequences i) : Members i owlAllDifferent ys :=
  (allDifferent_iff h group len edges).mpr (seq ys)

end Synchronized

/-- The three-property configuration of New-Feature-DisjointObjectProperties-002.
The three owl:differentFrom facts follow without another list. The
owl:AllDifferent conclusion additionally needs a reading of [a,b,c]. -/
theorem three {z s p q r a b c : i.idom}
    (typed : icext i z (i.iIri owlAllDisjointProperties))
    (link : i.iext (i.iIri owlMembers) z s) (read : SeqIs i s [p,q,r])
    (first : i.iext p x a) (second : i.iext q x b) (third : i.iext r x c) :
    i.iext (i.iIri owlDifferentFrom) a b ∧
    i.iext (i.iIri owlDifferentFrom) a c ∧
    i.iext (i.iIri owlDifferentFrom) b c ∧
    (Members i owlAllDifferent [a,b,c] ↔ ∃ t, SeqIs i t [a,b,c]) := by
  have group : Members i owlAllDisjointProperties [p,q,r] := ⟨z,s,typed,link,read⟩
  have edges : ∀ j : Fin 3, i.iext ([p,q,r].get j) x ([a,b,c].get j) := by
    rintro ⟨_ | _ | _ | k,hk⟩
    · exact first
    · exact second
    · exact third
    · omega
  have nd := distinct_targets h group (ys := [a,b,c]) rfl edges
  have apart : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    simpa [List.nodup_cons,and_assoc] using nd
  exact ⟨(h.differentFrom _ _).mpr apart.1,(h.differentFrom _ _).mpr apart.2.1,
    (h.differentFrom _ _).mpr apart.2.2,allDifferent_iff h group rfl edges⟩

#print axioms members_iff
#print axioms distinct_targets
#print axioms allDifferent_iff
#print axioms with_sequences
#print axioms three
end L4Factoidal.OWL.RdfBased.PropertyGroupWitness
