/-
OWL 2 Direct Semantics (2012), §§2.3.2–2.3.3, Tables 6–7.
OWL 2 RDF-Based Semantics (2012), Table 5.8.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An RDF domain or range condition is a universal implication on
the property extension. At a represented subject the exact image
condition covers every target, either an object or a data value.
-/
import L4Factoidal.OWL.CorrespondenceProperties

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {i : RDF.Interp} {e : Obj → i.idom}
    {params : Parameters i} {values : Option (ValueEmbedding Data i)}
    {r : ObjPropExpr} {p z : i.idom} {c : ClassExpr}
    {d : ValueEmbedding Data i} {u t : WfIri} {a : DataRange}

/-- Restrict the upper relation only on represented pairs. -/
theorem DataRole.subproperty_iff (sub : DataRole I i e d u)
    (sup : ∀ x y, I.dp t x y ↔ i.iext (i.iIri t) (e x) (d.val y))
    (h : SemanticTables i params) (ann : List Annotation) :
    i.iext (i.iIri rdfsSubPropertyOf) (i.iIri u) (i.iIri t) ↔
      icext i (i.iIri u) (i.iIri RDFS.rdfProperty) ∧
      icext i (i.iIri t) (i.iIri RDFS.rdfProperty) ∧
      I.holds (.subDataPropertyOf ann u t) ∧
      Outside e (fun x => ∀ y, i.iext (i.iIri u) x y → i.iext (i.iIri t) x y) := by
  rw [h.relations.subPropertyOf]
  exact and_congr Iff.rfl (and_congr Iff.rfl (Image.inclusion_iff d.val sub sup))

/-- Domain and range.
Says: in each case the RDF edge requires typing, the corresponding
Direct axiom and the implication on all other subjects.
Does not say: property assertions are required to exist. -/
theorem Role.domain_iff (role : Role I i e r p)
    (part : Aligned I i e params values c z) (inj : ∀ x y, e x = e y → x = y)
    (h : SemanticTables i params) (ann : List Annotation) :
    i.iext (i.iIri rdfsDomain) p z ↔
      icext i p (i.iIri RDFS.rdfProperty) ∧ icext i z (i.iIri RDFS.rdfsClass) ∧
      I.holds (.objectPropertyDomain ann r c) ∧
      Outside e (fun x => ∀ y, i.iext p x y → icext i x z) := by
  rw [h.relations.domain]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (Image.inclusion_iff e role (fun x y => part.extension inj h x)))

theorem Role.range_iff (role : Role I i e r p)
    (part : Aligned I i e params values c z) (inj : ∀ x y, e x = e y → x = y)
    (h : SemanticTables i params) (ann : List Annotation) :
    i.iext (i.iIri rdfsRange) p z ↔
      icext i p (i.iIri RDFS.rdfProperty) ∧ icext i z (i.iIri RDFS.rdfsClass) ∧
      I.holds (.objectPropertyRange ann r c) ∧
      Outside e (fun x => ∀ y, i.iext p x y → icext i y z) := by
  rw [h.relations.range]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (Image.inclusion_iff e role (fun x y => part.extension inj h y)))

theorem DataRole.domain_iff (role : DataRole I i e d u)
    (part : Aligned I i e params values c z) (inj : ∀ x y, e x = e y → x = y)
    (h : SemanticTables i params) (ann : List Annotation) :
    i.iext (i.iIri rdfsDomain) (i.iIri u) z ↔
      icext i (i.iIri u) (i.iIri RDFS.rdfProperty) ∧ icext i z (i.iIri RDFS.rdfsClass) ∧
      I.holds (.dataPropertyDomain ann u c) ∧
      Outside e (fun x => ∀ y, i.iext (i.iIri u) x y → icext i x z) := by
  rw [h.relations.domain]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (Image.inclusion_iff d.val role (fun x y => part.extension inj h x)))

theorem DataRole.range_iff (role : DataRole I i e d u)
    (part : RangeAligned I i d params a z)
    (h : SemanticTables i params) (ann : List Annotation) :
    i.iext (i.iIri rdfsRange) (i.iIri u) z ↔
      icext i (i.iIri u) (i.iIri RDFS.rdfProperty) ∧ icext i z (i.iIri RDFS.rdfsClass) ∧
      I.holds (.dataPropertyRange ann u a) ∧
      Outside e (fun x => ∀ y, i.iext (i.iIri u) x y → icext i y z) := by
  rw [h.relations.range]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (Image.inclusion_iff d.val role (fun x y => part.extension h y)))

#print axioms DataRole.subproperty_iff
#print axioms Role.domain_iff
#print axioms Role.range_iff
#print axioms DataRole.domain_iff
#print axioms DataRole.range_iff
end L4Factoidal.OWL.Correspondence
