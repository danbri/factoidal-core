/-
OWL 2 Direct Semantics (Second Edition), Table 6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.9, 5.11 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A chain [p,q] included in p permits arbitrary further q steps after
the initial p step. Transitivity asks for a second p step instead.
The common relational argument is independent of the representation
of properties and of any RDF list or structural parsing algorithm.
-/
import L4Factoidal.OWL.DirectAxioms
import L4Factoidal.OWL.RdfBased.PropertyTables
import L4Factoidal.OWL.RdfBased.RelationTables

namespace L4Factoidal.OWL.ChainTransitivity
open L4Factoidal.RDF Struct RdfBased RL

variable {α : Type} {P Q : α → α → Prop}

/-- Only second steps outside Q remain to be checked. -/
theorem remaining (chain : ∀ x y z, P x y → Q y z → P x z) :
    (∀ x y z, P x y → P y z → P x z) ↔
      ∀ x y z, P x y → P y z → ¬ Q y z → P x z := by
  constructor
  · exact fun h x y z xy yz _ => h x y z xy yz
  · intro h x y z xy yz
    by_cases step : Q y z
    · exact chain x y z xy step
    · exact h x y z xy yz step

section Direct
variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data) {p q : ObjPropExpr} {anns : List Annotation}
    (ax : I.holds (.subObjectPropertyOf anns (.chain [p,q]) p))
include ax

theorem direct_iff (target : List Annotation) :
    I.holds (.objectPropertyCharacteristic target .transitive p) ↔
      ∀ x y z, I.op p x y → I.op p y z → ¬ I.op q y z → I.op p x z :=
  remaining (fun x y z xy yz => ax x z ⟨y,xy,(I.chain_one q y z).mpr yz⟩)

theorem direct_of_inclusion {a : List Annotation}
    (sub : I.holds (.subObjectPropertyOf a (.single p) q)) :
    I.holds (.objectPropertyCharacteristic [] .transitive p) :=
  (direct_iff I ax []).mpr (fun _ y z _ yz miss =>
    False.elim (miss ((I.holds_sub_single a p q).mp sub y z yz)))
end Direct

section Based
variable {i : RDF.Interp} {p q s : i.idom}
    (h : PropertyTables i) (read : SeqIs i s [p,q])
    (ax : i.iext (i.iIri owlPropertyChainAxiom) p s)
include h read ax

theorem rdf_iff :
    icext i p (i.iIri owlTransitiveProperty) ↔
      ∀ x y z, i.iext p x y → i.iext p y z → ¬ i.iext q y z → i.iext p x z := by
  rw [h.transitive,and_iff_right (((h.chain _ _ _ read).mp ax).1)]
  exact remaining (fun x y z xy yz => h.condChain2Compose _ _ _ _ x y z ax read xy yz)

theorem rdf_of_inclusion (r : RelationTables i)
    (sub : i.iext (i.iIri rdfsSubPropertyOf) p q) :
    icext i p (i.iIri owlTransitiveProperty) :=
  (rdf_iff h read ax).mpr (fun _ y z _ yz miss =>
    False.elim (miss (((r.subPropertyOf _ _).mp sub).2.2 y z yz)))

/-- A finite q-path can have length zero. No RDF resource
representing the longer composite sequence is needed. -/
theorem rdf_iterate {steps : List i.idom} (onlyQ : ∀ u ∈ steps, u = q)
    {x y z : i.idom} (initial : i.iext p x y) (path : PropertyPath i steps y z) :
    i.iext p x z := by
  induction steps generalizing y with
  | nil =>
    change y = z at path
    exact path ▸ initial
  | cons u us ih =>
    obtain ⟨w,yw,tail⟩ := path
    have eq := onlyQ u List.mem_cons_self
    subst u
    exact ih (fun v hv => onlyQ v (List.mem_cons_of_mem _ hv))
      (h.condChain2Compose _ _ _ _ _ _ _ ax read initial yw) tail
end Based

#print axioms remaining
#print axioms direct_iff
#print axioms direct_of_inclusion
#print axioms rdf_iff
#print axioms rdf_of_inclusion
#print axioms rdf_iterate
end L4Factoidal.OWL.ChainTransitivity
