import L4Factoidal.OWL.RdfBased.RelationTables

/-! Controls for the OWL 2 RDF-Based relation tables in isolation. -/

namespace L4Factoidal.OWL.RdfBased.RelationTablesTests
open L4Factoidal.RDF RL RelationTables

/-! ## Consistency of these rows alone

Only rdf:nil reads as a sequence, and only as the empty sequence.
The three n-ary classes all denote 3, with every resource a member.
Both links to the empty sequence exist. IP and IC are empty here.
This reduct is deliberately outside the vocabulary typing conditions
required of a full interpretation. -/

private def den (a : WfIri) : Nat :=
  if a == owlSameAs then 1
  else if a == owlDifferentFrom then 2
  else if a == rdfType || a == rdfNil || a == owlMembers || a == owlDistinctMembers ||
    a == owlAllDifferent || a == owlAllDisjointClasses || a == owlAllDisjointProperties
  then 3
  else 0

private def exampleInterp : Interp where
  idom := Nat
  idomWit := 0
  iIri := den
  iLit _ := 0
  iTt _ _ _ := 0
  iext p x y := match p with
    | 1 => x = y
    | 2 => x ≠ y
    | 3 => y = 3
    | _ => False

private theorem untyped {Q : Prop} : False ↔ (0 : Nat) = 3 ∧ Q :=
  ⟨False.elim, fun h => Nat.zero_ne_add_one _ h.1⟩

private theorem onlyEmpty {kind link : WfIri} {P : List exampleInterp.idom → Prop}
    (nil : P []) (witness : ∃ z, icext exampleInterp z (exampleInterp.iIri kind) ∧
      exampleInterp.iext (exampleInterp.iIri link) z (exampleInterp.iIri rdfNil)) :
    SequenceCondition exampleInterp kind link P := by
  intro s xs seq
  cases xs with
  | nil =>
    rw [SeqIs] at seq
    subst s
    exact ⟨fun _ => nil, fun _ => witness⟩
  | cons a rest =>
    rw [SeqIs] at seq
    obtain ⟨_,impossible,_⟩ := seq
    exact False.elim impossible

private theorem exampleTables : RelationTables exampleInterp where
  subClassOf _ _ := untyped
  subPropertyOf _ _ := untyped
  domain _ _ := untyped
  range _ _ := untyped
  sameAs _ _ := Iff.rfl
  differentFrom _ _ := Iff.rfl
  equivalentClass _ _ := untyped
  disjointWith _ _ := untyped
  equivalentProperty _ _ := untyped
  propertyDisjointWith _ _ := untyped
  disjointUnionOf _ _ _ _ := untyped
  allDifferent := onlyEmpty List.nodup_nil ⟨exampleInterp.idomWit,rfl,rfl⟩
  distinctMembers := onlyEmpty List.nodup_nil ⟨exampleInterp.idomWit,rfl,rfl⟩
  allDisjointClasses := onlyEmpty (by simp [DisjointClasses]) ⟨exampleInterp.idomWit,rfl,rfl⟩
  allDisjointProperties := onlyEmpty (by simp [DisjointProperties]) ⟨exampleInterp.idomWit,rfl,rfl⟩

/-- Empty extensions alone do not make two resources equivalent classes. -/
theorem typingMatters : ∃ i : Interp, RelationTables i ∧
    ∃ c d, (∀ x, icext i x c ↔ icext i x d) ∧ ¬ i.iext (i.iIri owlEquivalentClass) c d := by
  refine ⟨exampleInterp,exampleTables,exampleInterp.idomWit,exampleInterp.iIri owlSameAs,?_,?_⟩
  · intro x
    change (0 : Nat) = 3 ↔ (1 : Nat) = 3
    decide
  · exact fun h => h

/-! ## Position and quantifier controls -/

private theorem pairIndices : (0 : Fin 2) ≠ 1 := by decide

variable {i : Interp} (h : RelationTables i)
include h

theorem emptyWitnesses :
    (∃ z, icext i z (i.iIri owlAllDifferent) ∧ i.iext (i.iIri owlMembers) z (i.iIri rdfNil)) ∧
    (∃ z, icext i z (i.iIri owlAllDifferent) ∧
      i.iext (i.iIri owlDistinctMembers) z (i.iIri rdfNil)) :=
  ⟨(h.allDifferent _ [] (by simp [SeqIs])).mpr List.nodup_nil,
   (h.distinctMembers _ [] (by simp [SeqIs])).mpr List.nodup_nil⟩

theorem incompatibleReadings {s a b : i.idom}
    (single : SeqIs i s [a]) (double : SeqIs i s [b,b]) : False := by
  have nodup := (h.allDifferent.readings single double).mp (by simp)
  simp at nodup

theorem repeatedClass {s c z : i.idom} (seq : SeqIs i s [c,c])
    (typed : icext i z (i.iIri owlAllDisjointClasses)) (link : i.iext (i.iIri owlMembers) z s) :
    ∀ x, ¬ icext i x c := by
  have apart := ((h.allDisjointClasses s _ seq).mp ⟨z,typed,link⟩).2
  exact fun x hx => apart (0 : Fin 2) (1 : Fin 2) pairIndices x hx hx

theorem repeatedProperty {s p z : i.idom} (seq : SeqIs i s [p,p])
    (typed : icext i z (i.iIri owlAllDisjointProperties)) (link : i.iext (i.iIri owlMembers) z s) :
    ∀ x y, ¬ i.iext p x y := by
  have apart := ((h.allDisjointProperties s _ seq).mp ⟨z,typed,link⟩).2
  exact fun x y edge => apart (0 : Fin 2) (1 : Fin 2) pairIndices x y edge edge

theorem emptyDisjointUnion (c : i.idom) :
    i.iext (i.iIri VocabularyTables.owlDisjointUnionOf) c (i.iIri rdfNil) ↔
      icext i c (i.iIri RDFS.rdfsClass) ∧ ∀ x, ¬ icext i x c := by
  rw [h.disjointUnionOf c _ [] (by simp [SeqIs])]
  simp [DisjointClasses]

theorem repeatedEmptyClass {s c : i.idom} (seq : SeqIs i s [c,c])
    (typed : icext i c (i.iIri RDFS.rdfsClass)) (empty : ∀ x, ¬ icext i x c) :
    i.iext (i.iIri VocabularyTables.owlDisjointUnionOf) c s := by
  apply (h.disjointUnionOf _ _ _ seq).mpr
  refine ⟨typed,⟨by simp [typed],?_⟩,by simp⟩
  intro j k _ x hx
  have same : [c,c].get j = c :=
    (List.mem_cons.mp (List.get_mem [c,c] j)).elim id List.mem_singleton.mp
  rw [same] at hx
  exact False.elim (empty x hx)

#print axioms typingMatters
#print axioms incompatibleReadings
#print axioms repeatedClass
#print axioms repeatedProperty
#print axioms emptyDisjointUnion
#print axioms repeatedEmptyClass
#print axioms emptyWitnesses

end L4Factoidal.OWL.RdfBased.RelationTablesTests
