/-
OWL 2 Profiles §4.3, Tables 4 and 8. The two editions publish
the same rule bodies. The datatype meanings are parameters.
https://www.w3.org/TR/2009/REC-owl2-profiles-20091027/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules
-/
import L4Factoidal.OWL.RLFirstOrder
import L4Factoidal.OWL.ProfileVocabulary
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RL.FO
open L4Factoidal.RDF Spec2004 RdfBased.Rdf2004

variable {D A : Type}

def Model.same (m : Model D) (x y : D) : Prop := m.T x (m.iri owlSameAs) y

/-- Table 4. Reflexivity is triggered by occurrence in a T atom.
The relation may identify distinct first-order denotations. -/
structure Equality (m : Model D) : Prop where
  eqRef : ∀ {s p o}, m.T s p o → m.same s s ∧ m.same p p ∧ m.same o o
  eqSym : ∀ {x y}, m.same x y → m.same y x
  eqTrans : ∀ {x y z}, m.same x y → m.same y z → m.same x z
  eqRepS : ∀ {s t p o}, m.same s t → m.T s p o → m.T t p o
  eqRepP : ∀ {p q s o}, m.same p q → m.T s p o → m.T s q o
  eqRepO : ∀ {o u s p}, m.same o u → m.T s p o → m.T s p u
  eqDiff1 : ∀ {x y}, m.same x y → m.T x (m.iri owlDifferentFrom) y → False
  eqDiff2 : ∀ {x y zs a b}, m.T x (m.iri rdfType) (m.iri owlAllDifferent) →
    m.T x (m.iri owlMembers) y → m.LIST y zs → Earlier a b zs → m.same a b → False
  eqDiff3 : ∀ {x y zs a b}, m.T x (m.iri rdfType) (m.iri owlAllDifferent) →
    m.T x (m.iri owlDistinctMembers) y → m.LIST y zs → Earlier a b zs → m.same a b → False

/-- Table 8 ranges over literal constants. Preserve RDF 2004 plain
literals even when a typed literal has the same data value. -/
inductive LiteralName where
  | plain (l : Plain)
  | typed (l : Typed)

def Model.literal (m : Model D) : LiteralName → D
  | .plain l => m.plain l
  | .typed l => m.typed l

/-- A rule side condition requires a data value. Unrecognised and
ill-typed names acquire no value by default. -/
def Value (d : Specification A) : LiteralName → A → Prop
  | .plain l, v => l.Valid d.syntaxRules ∧ d.data.plain l = v
  | .typed l, v => l.Valid d.syntaxRules ∧
      ∃ k, d.data.entry l.datatype = some k ∧ d.data.lexical k l.text = some v

def Supported (u : WfIri) : Prop := u.val ∈ Profiles.rlDatatypes

/-- rdfs:Literal covers all data values. It has no lexical mapping. -/
def Contains (d : Specification A) (u : WfIri) (v : A) : Prop :=
  u = RDFS.rdfsLiteral ∨ ∃ k, d.data.entry u = some k ∧ d.data.value k v

structure Datatypes (d : Specification A) (m : Model D) : Prop where
  dtType1 : ∀ {u}, Supported u → m.T (m.iri u) (m.iri rdfType) (m.iri rdfsDatatype)
  dtType2 : ∀ {l v u}, Value d l v → Supported u → Contains d u v →
    m.T (m.literal l) (m.iri rdfType) (m.iri u)
  dtEq : ∀ {l k v}, Value d l v → Value d k v → m.same (m.literal l) (m.literal k)
  dtDiff : ∀ {l k v w}, Value d l v → Value d k w → v ≠ w →
    m.T (m.literal l) (m.iri owlDifferentFrom) (m.literal k)
  dtNotType : ∀ {l v u}, Value d l v → Supported u → ¬ Contains d u v →
    m.T (m.literal l) (m.iri rdfType) (m.iri u) → False

variable {m : Model D} {d : Specification A}

theorem Equality.replace (e : Equality m) {s t p q x y : D}
    (st : m.same s t) (pq : m.same p q) (xy : m.same x y) :
    m.T s p x ↔ m.T t q y :=
  ⟨fun h => e.eqRepO xy (e.eqRepP pq (e.eqRepS st h)),
   fun h => e.eqRepO (e.eqSym xy) (e.eqRepP (e.eqSym pq) (e.eqRepS (e.eqSym st) h))⟩

/-- A repeated member is a clash even when the two list positions
have the same value. LIST supplies a T occurrence for reflexivity. -/
theorem Equality.distinct (e : Equality m) {x y a : D} {xs : List D}
    (decl : m.T x (m.iri rdfType) (m.iri owlAllDifferent))
    (members : m.T x (m.iri owlMembers) y) (ls : m.LIST y xs)
    (twice : Earlier a a xs) : False := by
  apply e.eqDiff2 decl members ls twice
  have occurs : ∀ {h zs}, m.LIST h zs → a ∈ zs → m.same a a := by
    intro h zs l
    induction l with
    | single first _ =>
      intro mem
      rw [List.mem_singleton.mp mem]
      exact (e.eqRef first).2.2
    | cons first _ _ ih =>
      intro mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact (e.eqRef first).2.2
      · exact ih later
  exact occurs ls twice.members.1

theorem Datatypes.type_iff (t : Datatypes d m) {l v u}
    (val : Value d l v) (supported : Supported u) :
    m.T (m.literal l) (m.iri rdfType) (m.iri u) ↔ Contains d u v :=
  ⟨fun h => Classical.byContradiction fun no => t.dtNotType val supported no h,
    t.dtType2 val supported⟩

theorem Datatypes.same_iff (t : Datatypes d m) (e : Equality m) {l k v w}
    (left : Value d l v) (right : Value d k w) :
    m.same (m.literal l) (m.literal k) ↔ v = w := by
  constructor
  · exact fun h => Classical.byContradiction fun ne => e.eqDiff1 h (t.dtDiff left right ne)
  · rintro rfl
    exact t.dtEq left right

theorem Datatypes.typed (t : Datatypes d m) {l : Typed} {v : A}
    (val : Value d (.typed l) v) (supported : Supported l.datatype) :
    m.T (m.typed l) (m.iri rdfType) (m.iri l.datatype) := by
  obtain ⟨k,entry,lex⟩ := val.2
  exact t.dtType2 val supported (.inr ⟨k,entry,d.data.inSpace _ _ entry _ _ lex⟩)

#print axioms Equality.replace
#print axioms Equality.distinct
#print axioms Datatypes.type_iff
#print axioms Datatypes.same_iff
#print axioms Datatypes.typed
end L4Factoidal.OWL.RL.FO
