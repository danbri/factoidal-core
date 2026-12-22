/-
The three infinite families in the diagram realise the value spaces
of the example parameters. This connects the two views of datatype
names required by RDF 2004 and OWL 2 RDF-Based Semantics.
-/
import L4Factoidal.OWL.RdfBased.Model.Data
import L4Factoidal.OWL.RdfBased.Model.Parameters

namespace L4Factoidal.OWL.RdfBased.Model.Toy
open L4Factoidal.RDF Spec2004 RL VocabularyTables

def index : Space → Kind
  | .natural => 16
  | .xml => 17
  | .string => 18
  | .other => 19

set_option maxHeartbeats 3000000 in
theorem name_std : ∀ u ∈ datatypeNames, name u = cls (index (key u)) := by
  decide +kernel

def realise : Atom → Node
  | .code k => cls (index k)
  | .number n => .number n
  | .xml n => .xml n
  | .plain a => .string a.text.length

private def recover : Node → Option Atom
  | .fixed i =>
    if i.val = 41 then some (.code .natural)
    else if i.val = 42 then some (.code .xml)
    else if i.val = 43 then some (.code .string)
    else if i.val = 44 then some (.code .other)
    else none
  | .number n => some (.number n)
  | .xml n => some (.xml n)
  | .string n => some (.plain ⟨spell n,none⟩)
  | _ => none

theorem realise_code (k : Space) : recover (realise (.code k)) = some (.code k) := by
  cases k <;> rfl

theorem realise_value (k : Space) {x : Atom} (hx : (dt k).value x) :
    recover (realise x) = some x := by
  obtain ⟨n,rfl⟩ := hx
  cases k <;> simp [recover,realise,val]

private theorem value_space (k : Space) (y : Node) :
    member (index k) y ↔ ∃ n, y = realise (val k n) := by
  cases k
  · exact number_iff _
  · exact xml_iff _
  · simpa [index,val,realise] using string_iff y
  · exact real_iff _

theorem extension (u : WfIri) (hu : u ∈ datatypeNames) (y : Node) :
    icext model y (model.iIri u) ↔ ∃ x, (dt (key u)).value x ∧ realise x = y := by
  change icext model y (name u) ↔ _
  rw [name_std u hu,classOf,value_space]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨_,⟨n,rfl⟩,rfl⟩
  · rintro ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩

theorem same_key {u w : WfIri} (hu : u ∈ datatypeNames) (hw : w ∈ datatypeNames)
    (eq : model.iIri u = model.iIri w) : key u = key w := by
  change name u = name w at eq
  rw [name_std u hu,name_std w hw] at eq
  have inj : ∀ a b, index a = index b → a = b := by
    intro a b
    cases a <;> cases b <;> decide
  exact inj _ _ (cls_inj eq)

theorem faithful {v : Vocabulary} (plain : ∀ l, v.plain l → ∃ n, l = ⟨spell n,none⟩) (x y : Atom)
    (hx : data.Active v x) (hy : data.Active v y) (eq : realise x = realise y) : x = y := by
  have active : ∀ z, data.Active v z → recover (realise z) = some z := by
    rintro z (⟨l,h,_⟩ | ⟨u,d,h,mem⟩)
    · obtain ⟨n,rfl⟩ := plain l h
      subst z
      exact realise_value .string ⟨n,rfl⟩
    obtain ⟨_,rfl⟩ := entry.mp h
    rcases mem with rfl | hz
    · exact realise_code _
    · exact realise_value (key u) hz
  exact Option.some.inj ((active _ hx).symm.trans ((congrArg recover eq).trans (active _ hy)))

theorem values (iri : WfIri → Prop) (multiple : Bool) :
    DatatypeMaps.RealisesValues ref mapping iri model (parameters multiple) realise where
  covers := by
    intro u d h f v hv
    obtain ⟨_,rfl⟩ := mapped.mp h
    exact hv.elim
  facetsInVocabulary := by
    intro u d h f v hv
    obtain ⟨_,rfl⟩ := mapped.mp h
    exact hv.elim
  faithful := by
    intro u d w e x y h g hx hy eq
    obtain ⟨_,rfl⟩ := mapped.mp h
    obtain ⟨_,rfl⟩ := mapped.mp g
    exact Option.some.inj ((realise_value _ hx).symm.trans
      ((congrArg recover eq).trans (realise_value _ hy)))
  values := by
    intro u d h
    obtain ⟨hu,rfl⟩ := mapped.mp h
    exact extension u hu
  numbers _ := rfl
  space := by
    intro u d h f y
    obtain ⟨_,rfl⟩ := mapped.mp h
    exact ⟨fun hx => hx.elim,fun ⟨_,hx,_⟩ => hx⟩
  restrictions := by
    intro u d h f v hv
    obtain ⟨_,rfl⟩ := mapped.mp h
    exact hv.elim

#print axioms name_std
#print axioms faithful
#print axioms values
end L4Factoidal.OWL.RdfBased.Model.Toy
