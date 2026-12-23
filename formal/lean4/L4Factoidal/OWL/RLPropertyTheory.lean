/-
OWL 2 Profiles, second edition (11 December 2012), §4.3, Tables 5 and 9.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules

The variables in the tables range over the entire first-order domain,
including in predicate positions. In particular ?lt in prp-npa2 is a
variable. The tables make no additional type assertion about it.
-/
import L4Factoidal.OWL.RLFirstOrder
import L4Factoidal.OWL.EntityVocabulary

namespace L4Factoidal.OWL.RL.FO
open L4Factoidal.RDF

/-- Table 5. The built-in annotations are the nine properties of
Structural Specification §5.8, Table 5. The chain, disjointness and
key premises each use a single complete Table 3 list. -/
structure Properties {D : Type} (m : Model D) : Prop where
  prpAp : ∀ {ap : WfIri}, Struct.DL.AnnotationBuiltin ap →
    m.T (m.iri ap) (m.iri rdfType) (m.iri owlAnnotationProperty)
  prpDom : ∀ {p c x y}, m.T p (m.iri rdfsDomain) c → m.T x p y →
    m.T x (m.iri rdfType) c
  prpRng : ∀ {p c x y}, m.T p (m.iri rdfsRange) c → m.T x p y →
    m.T y (m.iri rdfType) c
  prpFp : ∀ {p x y₁ y₂}, m.T p (m.iri rdfType) (m.iri owlFunctionalProperty) →
    m.T x p y₁ → m.T x p y₂ → m.T y₁ (m.iri owlSameAs) y₂
  prpIfp : ∀ {p x₁ x₂ y}, m.T p (m.iri rdfType) (m.iri owlInverseFunctionalProperty) →
    m.T x₁ p y → m.T x₂ p y → m.T x₁ (m.iri owlSameAs) x₂
  prpIrp : ∀ {p x}, m.T p (m.iri rdfType) (m.iri owlIrreflexiveProperty) →
    m.T x p x → False
  prpSymp : ∀ {p x y}, m.T p (m.iri rdfType) (m.iri owlSymmetricProperty) →
    m.T x p y → m.T y p x
  prpAsyp : ∀ {p x y}, m.T p (m.iri rdfType) (m.iri owlAsymmetricProperty) →
    m.T x p y → m.T y p x → False
  prpTrp : ∀ {p x y z}, m.T p (m.iri rdfType) (m.iri owlTransitiveProperty) →
    m.T x p y → m.T y p z → m.T x p z
  prpSpo1 : ∀ {p₁ p₂ x y}, m.T p₁ (m.iri rdfsSubPropertyOf) p₂ →
    m.T x p₁ y → m.T x p₂ y
  prpSpo2 : ∀ {p h ps x y}, m.T p (m.iri owlPropertyChainAxiom) h →
    m.LIST h ps → m.Path ps x y → m.T x p y
  prpEqp1 : ∀ {p₁ p₂ x y}, m.T p₁ (m.iri owlEquivalentProperty) p₂ →
    m.T x p₁ y → m.T x p₂ y
  prpEqp2 : ∀ {p₁ p₂ x y}, m.T p₁ (m.iri owlEquivalentProperty) p₂ →
    m.T x p₂ y → m.T x p₁ y
  prpPdw : ∀ {p₁ p₂ x y}, m.T p₁ (m.iri owlPropertyDisjointWith) p₂ →
    m.T x p₁ y → m.T x p₂ y → False
  prpAdp : ∀ {x h ps pᵢ pⱼ u v}, m.T x (m.iri rdfType) (m.iri owlAllDisjointProperties) →
    m.T x (m.iri owlMembers) h → m.LIST h ps → Earlier pᵢ pⱼ ps →
    m.T u pᵢ v → m.T u pⱼ v → False
  prpInv1 : ∀ {p₁ p₂ x y}, m.T p₁ (m.iri owlInverseOf) p₂ →
    m.T x p₁ y → m.T y p₂ x
  prpInv2 : ∀ {p₁ p₂ x y}, m.T p₁ (m.iri owlInverseOf) p₂ →
    m.T x p₂ y → m.T y p₁ x
  /-- One shared value per key component. The rule has no NAMED guard.
  Separate components can have different witnesses. -/
  prpKey : ∀ {c h ps x y}, m.T c (m.iri owlHasKey) h → m.LIST h ps →
    m.T x (m.iri rdfType) c → m.T y (m.iri rdfType) c →
    (∀ p ∈ ps, ∃ z, m.T x p z ∧ m.T y p z) → m.T x (m.iri owlSameAs) y
  prpNpa1 : ∀ {x i₁ p i₂}, m.T x (m.iri owlSourceIndividual) i₁ →
    m.T x (m.iri owlAssertionProperty) p → m.T x (m.iri owlTargetIndividual) i₂ →
    m.T i₁ p i₂ → False
  prpNpa2 : ∀ {x i p lt}, m.T x (m.iri owlSourceIndividual) i →
    m.T x (m.iri owlAssertionProperty) p → m.T x (m.iri owlTargetValue) lt →
    m.T i p lt → False

/-- Table 9. Several rows share a restriction node across their
premises. The implications never require a new node to exist. -/
structure Schema {D : Type} (m : Model D) : Prop where
  scmCls : ∀ {c}, m.T c (m.iri rdfType) (m.iri owlClass) →
    m.T c (m.iri rdfsSubClassOf) c ∧ m.T c (m.iri owlEquivalentClass) c ∧
    m.T c (m.iri rdfsSubClassOf) (m.iri owlThing) ∧
    m.T (m.iri owlNothing) (m.iri rdfsSubClassOf) c
  scmSco : ∀ {c₁ c₂ c₃}, m.T c₁ (m.iri rdfsSubClassOf) c₂ →
    m.T c₂ (m.iri rdfsSubClassOf) c₃ → m.T c₁ (m.iri rdfsSubClassOf) c₃
  scmEqc1 : ∀ {c₁ c₂}, m.T c₁ (m.iri owlEquivalentClass) c₂ →
    m.T c₁ (m.iri rdfsSubClassOf) c₂ ∧ m.T c₂ (m.iri rdfsSubClassOf) c₁
  scmEqc2 : ∀ {c₁ c₂}, m.T c₁ (m.iri rdfsSubClassOf) c₂ →
    m.T c₂ (m.iri rdfsSubClassOf) c₁ → m.T c₁ (m.iri owlEquivalentClass) c₂
  scmOp : ∀ {p}, m.T p (m.iri rdfType) (m.iri owlObjectProperty) →
    m.T p (m.iri rdfsSubPropertyOf) p ∧ m.T p (m.iri owlEquivalentProperty) p
  scmDp : ∀ {p}, m.T p (m.iri rdfType) (m.iri owlDatatypeProperty) →
    m.T p (m.iri rdfsSubPropertyOf) p ∧ m.T p (m.iri owlEquivalentProperty) p
  scmSpo : ∀ {p₁ p₂ p₃}, m.T p₁ (m.iri rdfsSubPropertyOf) p₂ →
    m.T p₂ (m.iri rdfsSubPropertyOf) p₃ → m.T p₁ (m.iri rdfsSubPropertyOf) p₃
  scmEqp1 : ∀ {p₁ p₂}, m.T p₁ (m.iri owlEquivalentProperty) p₂ →
    m.T p₁ (m.iri rdfsSubPropertyOf) p₂ ∧ m.T p₂ (m.iri rdfsSubPropertyOf) p₁
  scmEqp2 : ∀ {p₁ p₂}, m.T p₁ (m.iri rdfsSubPropertyOf) p₂ →
    m.T p₂ (m.iri rdfsSubPropertyOf) p₁ → m.T p₁ (m.iri owlEquivalentProperty) p₂
  scmDom1 : ∀ {p c₁ c₂}, m.T p (m.iri rdfsDomain) c₁ →
    m.T c₁ (m.iri rdfsSubClassOf) c₂ → m.T p (m.iri rdfsDomain) c₂
  scmDom2 : ∀ {p₁ p₂ c}, m.T p₂ (m.iri rdfsDomain) c →
    m.T p₁ (m.iri rdfsSubPropertyOf) p₂ → m.T p₁ (m.iri rdfsDomain) c
  scmRng1 : ∀ {p c₁ c₂}, m.T p (m.iri rdfsRange) c₁ →
    m.T c₁ (m.iri rdfsSubClassOf) c₂ → m.T p (m.iri rdfsRange) c₂
  scmRng2 : ∀ {p₁ p₂ c}, m.T p₂ (m.iri rdfsRange) c →
    m.T p₁ (m.iri rdfsSubPropertyOf) p₂ → m.T p₁ (m.iri rdfsRange) c
  scmHv : ∀ {c₁ c₂ i p₁ p₂}, m.T c₁ (m.iri owlHasValue) i →
    m.T c₁ (m.iri owlOnProperty) p₁ → m.T c₂ (m.iri owlHasValue) i →
    m.T c₂ (m.iri owlOnProperty) p₂ → m.T p₁ (m.iri rdfsSubPropertyOf) p₂ →
    m.T c₁ (m.iri rdfsSubClassOf) c₂
  scmSvf1 : ∀ {c₁ c₂ y₁ y₂ p}, m.T c₁ (m.iri owlSomeValuesFrom) y₁ →
    m.T c₁ (m.iri owlOnProperty) p → m.T c₂ (m.iri owlSomeValuesFrom) y₂ →
    m.T c₂ (m.iri owlOnProperty) p → m.T y₁ (m.iri rdfsSubClassOf) y₂ →
    m.T c₁ (m.iri rdfsSubClassOf) c₂
  scmSvf2 : ∀ {c₁ c₂ y p₁ p₂}, m.T c₁ (m.iri owlSomeValuesFrom) y →
    m.T c₁ (m.iri owlOnProperty) p₁ → m.T c₂ (m.iri owlSomeValuesFrom) y →
    m.T c₂ (m.iri owlOnProperty) p₂ → m.T p₁ (m.iri rdfsSubPropertyOf) p₂ →
    m.T c₁ (m.iri rdfsSubClassOf) c₂
  scmAvf1 : ∀ {c₁ c₂ y₁ y₂ p}, m.T c₁ (m.iri owlAllValuesFrom) y₁ →
    m.T c₁ (m.iri owlOnProperty) p → m.T c₂ (m.iri owlAllValuesFrom) y₂ →
    m.T c₂ (m.iri owlOnProperty) p → m.T y₁ (m.iri rdfsSubClassOf) y₂ →
    m.T c₁ (m.iri rdfsSubClassOf) c₂
  scmAvf2 : ∀ {c₁ c₂ y p₁ p₂}, m.T c₁ (m.iri owlAllValuesFrom) y →
    m.T c₁ (m.iri owlOnProperty) p₁ → m.T c₂ (m.iri owlAllValuesFrom) y →
    m.T c₂ (m.iri owlOnProperty) p₂ → m.T p₁ (m.iri rdfsSubPropertyOf) p₂ →
    m.T c₂ (m.iri rdfsSubClassOf) c₁
  scmInt : ∀ {c h cs}, m.T c (m.iri owlIntersectionOf) h → m.LIST h cs →
    ∀ cᵢ ∈ cs, m.T c (m.iri rdfsSubClassOf) cᵢ
  scmUni : ∀ {c h cs}, m.T c (m.iri owlUnionOf) h → m.LIST h cs →
    ∀ cᵢ ∈ cs, m.T cᵢ (m.iri rdfsSubClassOf) c

variable {D : Type} {m : Model D} {x y z p q c h : D} {ps qs : List D}

/-- The variables z₁,…,zₙ in a ground instance of prp-key. Each
position binds the same value on the two sides of the rule. -/
inductive Model.KeyValues (m : Model D) (x y : D) : List D → List D → Prop where
  | nil : KeyValues m x y [] []
  | cons {p z ps zs} (left : m.T x p z) (right : m.T y p z)
      (tail : KeyValues m x y ps zs) : KeyValues m x y (p :: ps) (z :: zs)

/-- A witness per occurring property is equivalent to a tuple of
shared values in list order, even when a property occurs twice. -/
theorem Model.keyValues_iff :
    (∃ zs, m.KeyValues x y ps zs) ↔ ∀ p ∈ ps, ∃ z, m.T x p z ∧ m.T y p z := by
  induction ps with
  | nil => exact ⟨by simp,fun _ => ⟨[],.nil⟩⟩
  | cons p ps ih =>
    constructor
    · rintro ⟨zs,vals⟩ q mem
      cases vals with
      | cons left right tail =>
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨_,left,right⟩
        · exact ih.mp ⟨_,tail⟩ _ later
    · intro all
      obtain ⟨z,left,right⟩ := all _ List.mem_cons_self
      obtain ⟨zs,tail⟩ := ih.mpr fun q mem => all q (List.mem_cons_of_mem _ mem)
      exact ⟨z :: zs,.cons left right tail⟩

theorem Model.Path.append (left : m.Path ps x y) (right : m.Path qs y z) :
    m.Path (ps ++ qs) x z := by
  induction left with
  | nil => exact right
  | cons edge _ ih => exact .cons edge (ih right)

namespace Properties
variable (laws : Properties m)
include laws

/-- A property chain can cross an intermediate node anywhere in
the specified list. The two paths share that intermediate node. -/
theorem chain_parts (chain : m.T p (m.iri owlPropertyChainAxiom) h)
    (list : m.LIST h (ps ++ qs)) (left : m.Path ps x y) (right : m.Path qs y z) :
    m.T x p z :=
  laws.prpSpo2 chain list (left.append right)

/-- Each key value may be reached along its own pair of property
paths. The paths need agree only on the endpoint for that component. -/
theorem key_of_chains (key : m.T c (m.iri owlHasKey) h) (list : m.LIST h ps)
    (left : m.T x (m.iri rdfType) c) (right : m.T y (m.iri rdfType) c)
    (paths : ∀ p ∈ ps, ∃ head qs z,
      m.T p (m.iri owlPropertyChainAxiom) head ∧ m.LIST head qs ∧
      m.Path qs x z ∧ m.Path qs y z) : m.T x (m.iri owlSameAs) y := by
  apply laws.prpKey key list left right
  intro p mem
  obtain ⟨_,_,z,chain,seq,a,b⟩ := paths p mem
  exact ⟨z,laws.prpSpo2 chain seq a,laws.prpSpo2 chain seq b⟩

/-- Distinct positions can have the same denotation. An edge of that
property would then contradict prp-adp. -/
theorem repeated_disjoint {a : D}
    (group : m.T a (m.iri rdfType) (m.iri owlAllDisjointProperties))
    (members : m.T a (m.iri owlMembers) h) (list : m.LIST h ps)
    (twice : Earlier p p ps) : ¬ m.T x p y :=
  fun edge => laws.prpAdp group members list twice edge edge

/-- A negative assertion can conflict with a path alone, without any
assertion of the direct edge or explicit type on the assertion node. -/
theorem negative_chain {a : D} (src : m.T a (m.iri owlSourceIndividual) x)
    (prop : m.T a (m.iri owlAssertionProperty) p)
    (tgt : m.T a (m.iri owlTargetIndividual) y ∨ m.T a (m.iri owlTargetValue) y)
    (chain : m.T p (m.iri owlPropertyChainAxiom) h) (list : m.LIST h ps) :
    ¬ m.Path ps x y := by
  intro path
  have edge := laws.prpSpo2 chain list path
  exact tgt.elim (fun t => laws.prpNpa1 src prop t edge) (fun t => laws.prpNpa2 src prop t edge)

end Properties

namespace Schema
variable (laws : Schema m) {a b : D}
include laws

/-- With a common intermediate restriction b, a wider filler and
larger property give a superclass for an existential restriction. -/
theorem some_variance (prop : m.T p (m.iri rdfsSubPropertyOf) q)
    (filler : m.T x (m.iri rdfsSubClassOf) y)
    (ax : m.T a (m.iri owlSomeValuesFrom) x) (ap : m.T a (m.iri owlOnProperty) p)
    (by' : m.T b (m.iri owlSomeValuesFrom) y) (bp : m.T b (m.iri owlOnProperty) p)
    (cy : m.T c (m.iri owlSomeValuesFrom) y) (cq : m.T c (m.iri owlOnProperty) q) :
    m.T a (m.iri rdfsSubClassOf) c :=
  laws.scmSco (laws.scmSvf1 ax ap by' bp filler) (laws.scmSvf2 by' bp cy cq prop)

/-- For universal restrictions the property inclusion runs in the
opposite direction. The filler inclusion keeps its direction. -/
theorem all_variance (prop : m.T p (m.iri rdfsSubPropertyOf) q)
    (filler : m.T x (m.iri rdfsSubClassOf) y)
    (ax : m.T a (m.iri owlAllValuesFrom) x) (aq : m.T a (m.iri owlOnProperty) q)
    (by' : m.T b (m.iri owlAllValuesFrom) y) (bq : m.T b (m.iri owlOnProperty) q)
    (cy : m.T c (m.iri owlAllValuesFrom) y) (cp : m.T c (m.iri owlOnProperty) p) :
    m.T a (m.iri rdfsSubClassOf) c :=
  laws.scmSco (laws.scmAvf1 ax aq by' bq filler) (laws.scmAvf2 cy cp by' bq prop)

end Schema

#print axioms Model.keyValues_iff
#print axioms Model.Path.append
#print axioms Properties.chain_parts
#print axioms Properties.key_of_chains
#print axioms Properties.repeated_disjoint
#print axioms Properties.negative_chain
#print axioms Schema.some_variance
#print axioms Schema.all_variance

end L4Factoidal.OWL.RL.FO
