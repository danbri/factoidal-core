/-
A source containing an isolated anonymous individual imports an
ontology with two attachments on another anonymous individual.
In the 2009 reading, a forest witness can use the isolated individual
as root for the combined axiom set. It is absent from the child's
closure. The 2012 reading requires the bound in each component.
-/
import L4Factoidal.OWL.GlobalCheck

namespace L4Factoidal.OWL.GlobalCheck.Tests
open Struct Struct.DL Struct.Imports L4Factoidal.RDF

private def address : WfIri := ⟨"urn:access:child",rfl⟩
private def p : ObjPropExpr := .prop ⟨"urn:role",rfl⟩
private def a : Individual := .named ⟨"urn:a",rfl⟩
private def free := Axiom.objectPropertyAssertion [] p (.anon "y") a
private def left := Axiom.objectPropertyAssertion [] p (.anon "x") a
private def right := Axiom.objectPropertyAssertion [] p a (.anon "x")

inductive Key where
  | importer | child

private def docs : Key → Ontology
  | .importer => { imports := [address], axioms := [free] }
  | .child => { axioms := [left,right] }

private def combined : Ontology := { axioms := [free,left,right] }

def source : Family Key where
  doc i := (docs i).written
  resolve i := if i = address then some .child else none
  apart := by
    intro i j m n x hm hn u v
    cases i <;> cases j <;> try rfl
    · simp [docs,Ontology.written] at hm hn
      subst m
      rcases hn with rfl | rfl <;>
        simp [uses,free,left,right,annotationsUse,a] at u v <;> grind
    · simp [docs,Ontology.written] at hm hn
      subst n
      rcases hm with rfl | rfl <;>
        simp [uses,free,left,right,annotationsUse,a] at u v <;> grind

theorem imported : Closure source.edge .importer .child :=
  .step .self ⟨address,List.mem_cons_self,by simp [source]⟩

private theorem whole : source.axiomSet .importer = combined.written.axioms := by
  funext b
  apply propext
  change (∃ i, Closure source.edge .importer i ∧ b ∈ (docs i).axioms) ↔ b ∈ [free,left,right]
  constructor
  · rintro ⟨(_|_),_,mem⟩
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp mem))
    · exact .tail _ mem
  · intro h
    rcases List.mem_cons.mp h with rfl | mem
    · exact ⟨.importer,.self,List.mem_cons_self⟩
    · exact ⟨.child,imported,mem⟩

private theorem own : source.axiomSet .child = (docs .child).written.axioms := by
  have only : ∀ i, Closure source.edge .child i → i = .child := by
    apply least (S := fun i : Key => i = .child) rfl
    rintro _ _ rfl ⟨_,mem,_⟩
    simp [source,docs,Ontology.written] at mem
  funext b
  apply propext
  constructor
  · rintro ⟨i,path,h⟩
    cases only i path
    exact h
  · exact fun h => ⟨.child,.self,h⟩

#guard check .firstBeforeXSD11 combined
#guard check .firstAfterXSD11 combined
#guard !check .second combined
#guard !family .firstAfterXSD11 [Key.importer,Key.child]
  (fun i _ => match i with | .importer => combined | .child => docs .child)

theorem root_alone : GlobalFor .firstAfterXSD11 (source.axiomSet .importer) := by
  rw [whole, ← check_iff]
  decide +kernel

theorem child_excluded : ¬ GlobalFor .firstAfterXSD11 (source.axiomSet .child) := by
  rw [own, ← check_iff]
  decide +kernel

theorem not_inherited : ¬ source.GlobalForEach .importer .firstAfterXSD11 :=
  fun h => child_excluded (h .child imported)

theorem second_rejects : ¬ GlobalFor .second (source.axiomSet .importer) := by
  rw [whole, ← check_iff]
  decide +kernel

-- The same non-anonymous restrictions apply in each reference period.
private def nonSimple : Ontology := { axioms := [
  .objectPropertyCharacteristic [] .transitive p,
  .objectPropertyCharacteristic [] .functional p] }
#guard !check .firstBeforeXSD11 nonSimple
#guard !check .firstAfterXSD11 nonSimple
#guard !check .second nonSimple

#print axioms imported
#print axioms root_alone
#print axioms child_excluded
#print axioms not_inherited
#print axioms second_rejects
end L4Factoidal.OWL.GlobalCheck.Tests
