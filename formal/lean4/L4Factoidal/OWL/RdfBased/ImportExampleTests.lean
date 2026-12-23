/-
Two distinct semantic questions for WebOnt-imports-011.
The root contains an owl:imports triple. Availability of the document
it names is an additional premise, checked by the catalogue client.
-/
import L4Factoidal.OWL.RdfBased.GraphCollections
import L4Factoidal.OWL.RdfBased.ImportExampleModel

namespace L4Factoidal.OWL.RdfBased.ImportExample
open L4Factoidal.RDF Spec2004 Model.Expanded
open Rdf2004 (Entails Consistent Merges)
open JointDatatypes (rdf)

def supplied : Collection := fun g => g = root ∨ g = support

/-- No particular datatype map or choice of tuple extension is needed. -/
theorem entails {A : Type} (d : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails d multiple supplied (· = goal) :=
  Rdf2004.subclass_across_graphs (doc := main) (a := socrates) (c := man) (u := mortal)
    (b := "b0") (g := root) (h := support)
    (.inl rfl) (.inr rfl) (.inl rfl) (.inr (.inr rfl))
    (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) (fun _ h => h)

variable {o : JointDatatypes.Options} (pair : XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
local notation "D" => rdf o AliasJoint.admitted tag r

include pair in
theorem availability :
    Rdf2004.Consistent D multiple supplied ∧
    Rdf2004.Entails D multiple supplied (· = goal) ∧
    Rdf2004.Consistent D multiple (· = root) ∧
    ¬ Rdf2004.Entails D multiple (· = root) (· = goal) := by
  have sat := consistent pair tag r multiple
  exact ⟨sat,entails _ _,sat.fewer (fun _ same => .inl same),root_nonentailment pair tag r multiple⟩

include pair in
theorem merged {g : Graph2004} (m : root.IsMerge support g) :
    Rdf2004.Consistent D multiple (· = g) ∧ Rdf2004.Entails D multiple (· = g) (· = goal) :=
  ⟨(Merges.pair m).consistent.mpr (consistent pair tag r multiple),
   (Merges.pair m).premise.mpr (entails _ _)⟩

#print axioms entails
#print axioms availability
#print axioms merged
end L4Factoidal.OWL.RdfBased.ImportExample
