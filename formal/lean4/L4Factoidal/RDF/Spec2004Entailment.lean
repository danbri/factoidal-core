/-
RDF Semantics (10 February 2004), §§2.1, 3.2, 4.4, 5.2 and 6.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

Interpretations are of effective vocabularies. Each premise must be
true in the same interpretation, with its own blank-node assignment.
-/
import L4Factoidal.RDF.Spec2004Simple
import L4Factoidal.RDF.Spec2004Datatypes
import L4Factoidal.RDF.Spec2004Merge

namespace L4Factoidal.RDF.Spec2004
open L4Factoidal.RDFS

/-- A condition on the common reduct of RDF, RDFS and datatype
interpretations. The simple case has a different property domain. -/
abbrev Regime := Vocabulary → (i : Interp) → Assignment i → Prop

def Entails (σ : Syntax) (r : Regime) (gs : Collection) (g : Graph2004) : Prop :=
  ∀ v (i : Interp) (l : Assignment i), v.Valid σ → r v i l →
    (∀ h, gs h → Satisfies v l h) → Satisfies v l g

def Consistent (σ : Syntax) (r : Regime) (gs : Collection) : Prop :=
  ∃ v, ∃ i : Interp, ∃ l : Assignment i, v.Valid σ ∧ r v i l ∧ ∀ h, gs h → Satisfies v l h

/-- Fix the same external lexical space for all interpretations, leaving
the representation of the XML values in each universe free. -/
def XmlDomain (canonical : String → Prop) (v : Vocabulary) {X : Type}
    (xml : String → Option X) : Prop :=
  ∀ t, v.typed ⟨t,rdfXMLLiteral⟩ → (canonical t ↔ ∃ x, xml t = some x)

def rdf (canonical : String → Prop) : Regime :=
  fun v _ l => ∃ lv xml, XmlDomain canonical v xml ∧ Rdf v l lv xml

def rdfs (canonical : String → Prop) : Regime :=
  fun v _ l => ∃ xml, XmlDomain canonical v xml ∧ Rdfs v l xml

/-- Only well-formed RDF 2004 datatype maps define D-entailment. -/
structure DatatypeMap (A : Type) (canonical : String → Prop) (scope : XmlScope A) (reading : Reading) where
  data : Data A
  xml : data.Xml canonical (scope.excluded data reading)
  spaces : data.InhabitedSpaces

variable {A : Type} {canonical : String → Prop} {scope : XmlScope A} {reading : Reading}
  {σ : Syntax} {gs : Collection} {g h j : Graph2004} {r s : Regime}

def DatatypeMap.regime (D : DatatypeMap A canonical scope reading) : Regime :=
  fun v _ l => ∃ embed, DInterpretation D.data canonical scope reading v l embed

theorem Entails.strengthen (ent : Entails σ r gs g)
    (stronger : ∀ v i l, s v i l → r v i l) : Entails σ s gs g :=
  fun v i l valid model => ent v i l valid (stronger v i l model)

/-- §6, general monotonicity for regimes with a common reduct. Both
the set of graphs and the contents of each graph can grow. -/
theorem Entails.monotone {hs : Collection} (ent : Entails σ r gs g)
    (larger : ∀ u, gs u → ∃ w, hs w ∧ u.Subset w)
    (stronger : ∀ v i l, s v i l → r v i l) : Entails σ s hs g := by
  intro v i l ok sem sat
  apply ent v i l ok (stronger v i l sem)
  intro u hu
  obtain ⟨w,hw,sub⟩ := larger u hu
  exact (sat w hw).mono sub

theorem SimpleEntails.rdf_entails (ent : SimpleEntails σ gs g) :
    Entails σ (rdf canonical) gs g := by
  rintro v i l valid ⟨lv,xml,_,sem⟩ sat
  exact simpleTruth_rdf.mp (ent v i l _ _ lv valid sem.simple
    (fun h mem => simpleTruth_rdf.mpr (sat h mem)))

/-- Follows the quantified definitions in §§3.2, 4.4 and the
monotonicity lemma in §6. The W3C errata correct the direction
of the first implication following the definition in §4.4.
https://www.w3.org/2001/sw/RDFCore/errata#rdf-mt -/
theorem Entails.rdfs_entails (ent : Entails σ (rdf canonical) gs g) :
    Entails σ (rdfs canonical) gs g :=
  ent.strengthen fun _ _ _ ⟨xml,dom,sem⟩ => ⟨_,xml,dom,sem.toRdf⟩

theorem DConditions.rdfs {excluded : A → Prop} {D : Data A} {v : Vocabulary} {i : Interp} {l : Assignment i}
    {embed : A → i.idom} (sem : DConditions D v l embed) (x : D.Xml canonical excluded) :
    Spec2004.rdfs canonical v i l := by
  obtain ⟨d,hd⟩ := x.present
  refine ⟨_,?_,sem.toRdfs⟩
  intro t _
  rw [x.domain d hd t]
  simp only [Data.xml,hd,Option.bind_some]
  cases D.lexical d t <;> simp

theorem Entails.d_entails (ent : Entails σ (rdfs canonical) gs g)
    (D : DatatypeMap A canonical scope reading) : Entails σ D.regime gs g :=
  ent.strengthen fun _ _ _ ⟨_,xml,_,_,sem⟩ => sem.rdfs xml

theorem Entails.merge_premises {goal : Graph2004} (m : g.IsMerge h j) :
    Entails σ r (· = j) goal ↔ Entails σ r (fun k => k = g ∨ k = h) goal := by
  constructor
  · rintro ent v i l valid sem sat
    exact ent v i l valid sem (by simpa using m.satisfies.mpr ⟨sat g (.inl rfl),sat h (.inr rfl)⟩)
  · rintro ent v i l valid sem sat
    have pair := m.satisfies.mp (sat j rfl)
    apply ent v i l valid sem
    rintro _ (rfl | rfl)
    · exact pair.1
    · exact pair.2

theorem Entails.merge_goal (m : g.IsMerge h j) :
    Entails σ r gs j ↔ Entails σ r gs g ∧ Entails σ r gs h := by
  constructor
  · intro ent
    exact ⟨fun v i l ok sem sat => (m.satisfies.mp (ent v i l ok sem sat)).1,
      fun v i l ok sem sat => (m.satisfies.mp (ent v i l ok sem sat)).2⟩
  · rintro ⟨left,right⟩ v i l ok sem sat
    exact m.satisfies.mpr ⟨left v i l ok sem sat,right v i l ok sem sat⟩

theorem inconsistent_entails (bad : ¬ Consistent σ r gs) : Entails σ r gs g :=
  fun v i l ok sem sat => (bad ⟨v,i,l,ok,sem,sat⟩).elim

#print axioms Entails.monotone
#print axioms SimpleEntails.rdf_entails
#print axioms Entails.rdfs_entails
#print axioms Entails.d_entails
#print axioms Entails.merge_premises
#print axioms Entails.merge_goal
end L4Factoidal.RDF.Spec2004
