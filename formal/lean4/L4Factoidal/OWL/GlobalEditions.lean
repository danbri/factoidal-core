/-
OWL 2 Structural Specification, §§11.1–11.2.
https://www.w3.org/TR/2009/REC-owl2-syntax-20091027/#Global_Restrictions_on_Axioms_in_OWL_2_DL
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Global_Restrictions_on_Axioms_in_OWL_2_DL

Compare the same disambiguated, standardised-apart axioms and
the same set of OWL 2 datatype names under the published texts.
An implication here transfers neither a document mapping nor the
semantics of a key, literal, facet or test answer.
-/
import L4Factoidal.OWL.AnonymousEditions
import L4Factoidal.OWL.FamilyGlobal
import L4Factoidal.OWL.ToolConformance

namespace L4Factoidal.OWL.Struct.DL
open Structural Conformance

/-- The printed position and forest conditions depend on the edition.
The XSD reference change during the first edition does not change them. -/
def AnonymousFor (ref : OWL2Reference) (written : Axiom → Prop) : Prop :=
  match ref with
  | .firstBeforeXSD11 | .firstAfterXSD11 => Anonymous2009 written
  | .second => Anonymous (image axiomId written)

/-- All five groups of global restrictions. The other four use the
same structural identities, hierarchy and datatype names in both texts. -/
def GlobalFor (ref : OWL2Reference) (written : Axiom → Prop) : Prop :=
  let ax := image axiomId written
  TopData ax ∧ Datatypes StandardDatatype ax ∧ SimplePositions (Simple ax) ax ∧
    Regular ax ∧ AnonymousFor ref written

variable {written : Axiom → Prop} {Id : Type}

theorem global_second_iff : GlobalFor .second written ↔ Global (image axiomId written) :=
  ⟨fun ⟨t,d,s,h,a⟩ => ⟨t,d,s,h,a⟩,
    fun g => ⟨g.topData,g.datatypes,g.roles,g.hierarchy,g.anonymous⟩⟩

theorem global_first_iff :
    GlobalFor .firstBeforeXSD11 written ↔ GlobalFor .firstAfterXSD11 written := Iff.rfl

theorem GlobalFor.of_second (ok : GlobalFor .second written) (ref : OWL2Reference) :
    GlobalFor ref written := by
  obtain ⟨t,d,s,h,a⟩ := ok
  have old := Anonymous.first_edition (written := written) a
  refine ⟨t,d,s,h,?_⟩
  cases ref <;> first | exact a | exact old

/-- The additional freedom to join components in 2009 applies within
each closure. A witness outside an imported source's own closure
cannot be used to satisfy the conditions on that source. -/
def Family.GlobalForEach (F : Family Id) (root : Id) (ref : OWL2Reference) : Prop :=
  ∀ o, Imports.Closure F.edge root o → GlobalFor ref (F.axiomSet o)

variable {F : Family Id} {root : Id}

theorem Family.global_second : F.GlobalForEach root .second ↔ F.AllGlobal root :=
  ⟨fun h o p => global_second_iff.mp (h o p),
    fun h o p => global_second_iff.mpr (h o p)⟩

theorem Family.AllGlobal.for_reference (ok : F.AllGlobal root) (ref : OWL2Reference) :
    F.GlobalForEach root ref := fun o p => (global_second.mpr ok o p).of_second ref

/-- On fixed written input the only new obstructions in 2012 are
the class positions and the bound on each asserted component. -/
theorem global_upgrade (old : GlobalFor .firstAfterXSD11 written) :
    GlobalFor .second written ↔
      (∀ a, image axiomId written a →
        Position.EveryClass (Position.InClass Anon.ClassPositions) a) ∧
      Anon.NamedBound (image axiomId written) := by
  obtain ⟨t,d,s,h,a⟩ := old
  obtain ⟨positions,forest,unique,_⟩ := (anonymous2009_iff written).mp a
  constructor
  · intro good
    have checks := (global_second_iff.mp good).anonymous
    exact ⟨fun x mem => (checks.1 x mem).2,checks.2.2.2⟩
  · rintro ⟨c,b⟩
    exact ⟨t,d,s,h,⟨fun x mem => ⟨positions x mem,c x mem⟩,forest,unique,b⟩⟩

#print axioms global_second_iff
#print axioms global_first_iff
#print axioms GlobalFor.of_second
#print axioms Family.global_second
#print axioms Family.AllGlobal.for_reference
#print axioms global_upgrade
end L4Factoidal.OWL.Struct.DL
