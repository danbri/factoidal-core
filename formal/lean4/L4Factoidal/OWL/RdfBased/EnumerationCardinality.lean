/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.3, 5.5, 5.6 and 5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Count the denotations in an enumeration. No unique-name assumption,
restriction on the shape of a graph, or finite universe is needed.
-/
import L4Factoidal.OWL.EnumerationSize
import L4Factoidal.OWL.RdfBased.BooleanTables
import L4Factoidal.OWL.RdfBased.RelationTables
import L4Factoidal.OWL.RdfBased.RestrictionTables

namespace L4Factoidal.OWL.RdfBased.EnumerationCardinality
open L4Factoidal.RDF RL RestrictionTables VocabularyTables

variable {i : RDF.Interp} {s c : i.idom} {xs : List i.idom}
  (booleans : BooleanTables i) (relations : RelationTables i)
  (read : SeqIs i s xs) (enumerated : i.iext (i.iIri owlOneOf) c s)

include booleans read enumerated

/-- Table 5.5, cardinality of the extension of an enumerated class. -/
theorem size :
    Bound.exactly.holds xs.length (fun x => icext i x c) ↔ xs.Nodup :=
  Direct.enumeration_size_iff ((booleans.oneOf c s xs read).mp enumerated).2

include relations

/-- Table 5.10, both spellings.
Says: the class has one member per position iff a witness for the
chosen AllDifferent link exists at this head.
Does not say: the witnesses for the two links are identical. -/
theorem allDifferent {link : WfIri} (which : link = owlMembers ∨ link = owlDistinctMembers) :
    Bound.exactly.holds xs.length (fun x => icext i x c) ↔
      ∃ z, icext i z (i.iIri owlAllDifferent) ∧ i.iext (i.iIri link) z s := by
  rw [size booleans read enumerated]
  rcases which with rfl | rfl
  · exact (relations.allDifferent s xs read).symm
  · exact (relations.distinctMembers s xs read).symm

/-- If the same head also has an AllDifferent witness, all its readings
enumerate the same members once each. Their order may still differ. -/
theorem readings {ys : List i.idom} (other : SeqIs i s ys)
    (w : ∃ z, icext i z (i.iIri owlAllDifferent) ∧ i.iext (i.iIri owlMembers) z s) :
    xs.Perm ys := by
  apply (List.perm_ext_iff_of_nodup ((relations.allDifferent _ _ read).mp w)
    ((relations.allDifferent _ _ other).mp w)).mpr
  intro x
  exact (((booleans.oneOf _ _ _ read).mp enumerated).2 x).symm.trans
    (((booleans.oneOf _ _ _ other).mp enumerated).2 x)

/-- Table 5.6, exact qualified cardinality on the universal property.
Every subject has all class members as qualifying successors. -/
theorem qualified {nn : NonnegativeValues i} (props : VocabularyTables.Properties i)
    (restrictions : RestrictionTables i nn) {z : i.idom}
    (count : i.iext (i.iIri owlQualifiedCardinality) z (nn.value xs.length))
    (prop : i.iext (i.iIri owlOnProperty) z (i.iIri owlTopObjectProperty))
    (qualifier : i.iext (i.iIri owlOnClass) z c) (x : i.idom) :
    icext i x z ↔ ∃ a, icext i a (i.iIri owlAllDifferent) ∧
      i.iext (i.iIri owlDistinctMembers) a s := by
  rw [restrictions.onClass .exactly _ xs.length _ _ count prop qualifier x]
  simp only [props.topObjectProperty.2,true_and]
  exact allDifferent booleans relations read enumerated (.inr rfl)

#print axioms size
#print axioms allDifferent
#print axioms readings
#print axioms qualified
end L4Factoidal.OWL.RdfBased.EnumerationCardinality
