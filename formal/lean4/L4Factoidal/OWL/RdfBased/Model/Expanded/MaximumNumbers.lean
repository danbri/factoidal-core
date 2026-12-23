/-
OWL 2 RDF-Based Semantics (2012), Table 5.6 and §4.1.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers

Two selected integer values in the joint datatype map. The domain
contains all the other non-negative integers as well. Only the
maximum predicates of this interpretation select these two values.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
import L4Factoidal.OWL.RdfBased.Model.Expanded.Values
import L4Factoidal.OWL.RdfBased.MaximumNumerals

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
open L4Factoidal.RDF Spec2004 RL JointDatatypes

variable (o : Options) (pair : XmlPair o)

def natural (n : Nat) : Domain o :=
  DirectMap.nat (Assembly.Input.embed o.xml ∘ real) n

theorem natural_mem (n : Nat) :
    (direct o).space xsdNonNegativeInteger (natural o n) :=
  (DirectMap.nonnegative (numeric o) _).mpr ⟨n,rfl⟩

/-- The two members come from the shared exact number space. -/
noncomputable def numbers : Numbers (family o pair) where
  one := natural o 1
  two := natural o 2
  ne := fun eq => (by decide : (1 : Nat) ≠ 2) (DirectMap.nat_injective (numeric o) 1 2 eq)
  first _ := natural_mem o 1
  second _ := natural_mem o 2
  extra := ⟨natural o 3,fun _ => natural_mem o 3,
    fun eq => (by decide : (3 : Nat) ≠ 1) (DirectMap.nat_injective (numeric o) 3 1 eq),
    fun eq => (by decide : (3 : Nat) ≠ 2) (DirectMap.nat_injective (numeric o) 3 2 eq)⟩

variable (iri : WfIri → Prop) (tags : String → Prop) (r : Reading)
local notation "D" => rdf o iri tags r

theorem realise_one :
    realise o pair ((D).ref.nat 1) = U.value (numbers o pair).one :=
  value o pair (natural_mem o 1)

theorem realise_two :
    realise o pair ((D).ref.nat 2) = U.value (numbers o pair).two :=
  value o pair (natural_mem o 2)

/-- Reading a selected bound in either direction uses the entire
integer embedding. In particular no larger bound has the same image. -/
theorem selected_iff (n : Nat) :
    (realise o pair ((D).ref.nat n) = U.value (numbers o pair).one ∨
     realise o pair ((D).ref.nat n) = U.value (numbers o pair).two) ↔ n = 1 ∨ n = 2 := by
  rw [← realise_one o pair iri tags r,← realise_two o pair iri tags r]
  constructor
  · exact Or.imp (fun h => (D).ref.injective _ _ (injective o pair _ _ h))
      (fun h => (D).ref.injective _ _ (injective o pair _ _ h))
  · rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr rfl

/-- The ordinary model assignment uses the value dictated by the
datatype and lexical form, independently of the resource relations. -/
theorem assigned {i : RDF.Interp} (e : Domain o → i.idom) {t : Typed} {n : Nat}
    (ok : MaximumNumerals.check t n = true) :
    (assignment (i := i) D e).typed t = e ((D).ref.nat n) := by
  obtain ⟨entry,read⟩ := MaximumNumerals.numeral (source o iri tags) ok
  exact Carrier.typed entry read

theorem typed_one {i : RDF.Interp} (e : Domain o → i.idom) :
    (assignment (i := i) D e).typed ⟨"1",xsdNonNegativeInteger⟩ = e ((D).ref.nat 1) :=
  assigned o iri tags r (i := i) e (by decide +kernel)

/-- Every RDF 2004 preimage of an accepted numeric term is typed.
An alternative spelling of the number is harmless. -/
theorem assigned_term {i : RDF.Interp} (e : Domain o → i.idom) {a : BnodeAssignment i.idom}
    {x : Object} {px : x.Projectable} {u : Term} {n : Nat}
    (proj : x.project px = u) (ok : MaximumNumerals.checkTerm u n = true) :
    (assignment (i := i) D e).object a x = e ((D).ref.nat n) := by
  subst u
  rcases x with _ | _ | ⟨s,_ | _⟩ | t
  · contradiction
  · contradiction
  · exact (Bool.false_ne_true ok).elim
  · exact (Bool.false_ne_true ok).elim
  · exact assigned o iri tags r (i := i) e (t := t) ok

/-- The two values give exactly the intended cardinality bounds.
The unqualified and qualified maximum predicates can share this row. -/
theorem maximum_iff (x : U (family o pair)) (n : Nat) :
    extension (numbers o pair) (prop 17) x (realise o pair ((D).ref.nat n)) ↔
      x = cls 4 ∧ (n = 1 ∨ n = 2) :=
  (maximum (numbers o pair) _ _ rfl).trans (and_congr_right fun _ => selected_iff o pair iri tags r n)

#print axioms numbers
#print axioms realise_one
#print axioms realise_two
#print axioms selected_iff
#print axioms assigned
#print axioms typed_one
#print axioms assigned_term
#print axioms maximum_iff
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
