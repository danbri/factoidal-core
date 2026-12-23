/-
Evidence carried by the three ground import comparisons. Each answer
describes a particular collection of premises. No field depends on
the catalogue status, identifier or expected answer.
-/
import L4Factoidal.OWL.RdfBased.ImportChainTests

namespace L4Factoidal.OWL.RdfBased.ImportChains
open L4Factoidal.RDF Spec2004

structure Comparison where
  sample : Sample
  linked : Bool
  checked : ∀ {o : JointDatatypes.Options}, Model.Expanded.XmlPair o →
    ∀ (tag : String → Prop) (r : Reading) (multiple : Bool),
      let d := JointDatatypes.rdf o AliasJoint.admitted tag r
      Rdf2004.Consistent d multiple sample.rootOnly ∧
      Rdf2004.Consistent d multiple sample.allGraphs ∧
      Rdf2004.Consistent d multiple sample.selected ∧
      Rdf2004.Consistent d multiple (answer sample) ∧
      ¬ Rdf2004.Entails d multiple sample.rootOnly (answer sample) ∧
      Rdf2004.Entails d multiple sample.allGraphs (answer sample) ∧
      (Rdf2004.Entails d multiple sample.selected (answer sample) ↔ linked = true)

def direct : Comparison where
  sample := sample1
  linked := true
  checked := by
    intro o pair tag r m d
    have pos := positive1 d m
    have all := pos
    rw [selected1] at all
    have h : sample1 = sample1 ∨ sample1 = sample2 ∨ sample1 = sample3 := .inl rfl
    have sat := consistent_selected pair tag r m _ h
    exact ⟨consistent_root pair tag r m _ h,consistent_all pair tag r m _ h,
      sat,pos.preserves sat,root1 pair tag r m,all,fun _ => rfl,fun _ => pos⟩

def unlinked : Comparison where
  sample := sample2
  linked := false
  checked := by
    intro o pair tag r m d
    obtain ⟨no,sat⟩ := negative2 pair tag r m
    have root := no
    rw [selected2] at root
    have h : sample2 = sample1 ∨ sample2 = sample2 ∨ sample2 = sample3 := .inr (.inl rfl)
    exact ⟨consistent_root pair tag r m _ h,consistent_all pair tag r m _ h,
      consistent_selected pair tag r m _ h,sat,root,all2 d m,
      fun ent => (no ent).elim,fun bad => nomatch bad⟩

def transitive : Comparison where
  sample := sample3
  linked := true
  checked := by
    intro o pair tag r m d
    have pos := positive3 d m
    have all := pos
    rw [selected3] at all
    have h : sample3 = sample1 ∨ sample3 = sample2 ∨ sample3 = sample3 := .inr (.inr rfl)
    have sat := consistent_selected pair tag r m _ h
    exact ⟨consistent_root pair tag r m _ h,consistent_all pair tag r m _ h,
      sat,pos.preserves sat,root3 pair tag r m,all,fun _ => rfl,fun _ => pos⟩

#print axioms direct
#print axioms unlinked
#print axioms transitive
end L4Factoidal.OWL.RdfBased.ImportChains
