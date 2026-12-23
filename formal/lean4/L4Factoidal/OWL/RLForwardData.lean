/-
OWL 2 Profiles §4.3, Tables 4–8, and Mapping to RDF Graphs §2.1.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

The rules operate on FO(G) for every graph in the forward fragment.
The argument does not invoke the RDF-Based interpretation tables.
-/
import L4Factoidal.OWL.RLConsequence
import L4Factoidal.OWL.MappingForwardData
import L4Factoidal.OWL.RdfBased.JointDatatypes

namespace L4Factoidal.OWL.RL.FO.Forward
open L4Factoidal.RDF Spec2004 Mapping.ForwardData RdfBased.Rdf2004

variable {A D : Type} {d : Specification A} {m : Model D}
    {o : Document} {g : Graph2004} {extra : Extra} {q x a : WfIri} {s t : Typed}

/-- Rule consequence.
Says: An assertion or cls-hv1 requires the indicated atom.
Does not say: The atom is present in the input. -/
theorem link (rules : Rules d m) (trans : Maps o g) (sat : m.Satisfies g)
    (h : Link o q x t) : m.T (m.iri x) (m.iri q) (m.typed t) := by
  obtain ⟨f,holds⟩ := sat
  rcases h with ha | hv
  · obtain ⟨_,sub⟩ := image trans ha
    exact holds ⟨.iri x,q,.typed t⟩ (sub _ rfl)
  · obtain ⟨z,sub⟩ := image trans hv
    have v := holds ⟨.bnode z,owlHasValue,.typed t⟩ (sub _ (.inr (.inr (.inr rfl))))
    have p := holds ⟨.bnode z,owlOnProperty,.iri q⟩ (sub _ (.inr (.inr (.inl rfl))))
    have mem := holds ⟨.iri x,rdfType,.bnode z⟩ (sub _ (.inl rfl))
    exact rules.classes.clsHv1 (x := f z) v p mem

/-- Refutation.
Says: prp-fp forces sameAs while dt-diff and eq-diff1 forbid it on distinct
data values.
Does not say: The sameAs predicate is logical equality. -/
theorem functional {u w : A} (trans : Maps o g) (func : Has o (.functional q))
    (left : Link o q x s) (right : Link o q x t)
    (ls : Value d (.typed s) u) (rt : Value d (.typed t) w) (ne : u ≠ w) :
    ¬ FO.Consistent d g extra := by
  rintro ⟨_,m,rules,_,sat⟩
  have l := link rules trans sat left
  have r := link rules trans sat right
  obtain ⟨f,holds⟩ := sat
  obtain ⟨_,sub⟩ := image trans func
  have fp := holds ⟨.iri q,rdfType,.iri owlFunctionalProperty⟩ (sub _ rfl)
  exact ne ((rules.datatypes.same_iff rules.equality ls rt).mp (rules.properties.prpFp fp l r))

/-- Refutation.
Says: prp-rng and dt-not-type clash on the specified value.
Does not say: Table 8 covers every datatype. -/
theorem range {u : A} (trans : Maps o g) (rng : Has o (.range q a))
    (val : Link o q x t) (ht : Value d (.typed t) u)
    (ha : Supported a) (out : ¬ Contains d a u) : ¬ FO.Consistent d g extra := by
  rintro ⟨_,m,rules,_,sat⟩
  have l := link rules trans sat val
  obtain ⟨f,holds⟩ := sat
  obtain ⟨_,sub⟩ := image trans rng
  have declaration := holds ⟨.iri q,rdfsRange,.iri a⟩ (sub _ rfl)
  exact rules.datatypes.dtNotType ht ha out (rules.properties.prpRng declaration l)

/-- Refutation.
Says: cls-hv2, cax-sco and cls-com exclude membership in the complement in
this case.
Does not say: Every existential restriction generates an edge. -/
theorem excluded (trans : Maps o g) (val : Link o q x t)
    (sub : Has o (.valueSub q a t)) (neg : Has o (.outside x a)) :
    ¬ FO.Consistent d g extra := by
  rintro ⟨_,m,rules,_,sat⟩
  have edge := link rules trans sat val
  obtain ⟨f,holds⟩ := sat
  obtain ⟨z,left⟩ := image trans sub
  obtain ⟨w,right⟩ := image trans neg
  have v := holds ⟨.bnode z,owlHasValue,.typed t⟩ (left _ (.inr (.inr (.inr rfl))))
  have p := holds ⟨.bnode z,owlOnProperty,.iri q⟩ (left _ (.inr (.inr (.inl rfl))))
  have incl := holds ⟨.bnode z,rdfsSubClassOf,.iri a⟩ (left _ (.inl rfl))
  have notA := holds ⟨.iri x,rdfType,.bnode w⟩ (right _ (.inl rfl))
  have compl := holds ⟨.bnode w,owlComplementOf,.iri a⟩ (right _ (.inr (.inr rfl)))
  have pos := rules.classAxioms.caxSco incl (rules.classes.clsHv2 v p edge)
  exact rules.classes.clsCom compl notA pos

/-- Syntax transfer.
Says: A valid translation supplies the typed literal side condition.
Does not say: Its lexical form necessarily denotes a value. -/
theorem literal_valid {σ : Spec2004.Syntax} (trans : Maps o g)
    (valid : g.Valid σ) (val : Link o q x t) : t.Valid σ := by
  apply valid.2.2
  rcases val with ha | hv
  · obtain ⟨_,sub⟩ := image trans ha
    exact ⟨⟨.iri x,q,.typed t⟩,sub _ rfl,rfl⟩
  · obtain ⟨z,sub⟩ := image trans hv
    exact ⟨⟨.bnode z,owlHasValue,.typed t⟩,sub _ (.inr (.inr (.inr rfl))),rfl⟩

open RdfBased.JointDatatypes
variable {opt : Options} {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {u : Domain opt}

/-- Table 8 side condition.
Says: The chosen map supplies a value for a valid literal with the stated
lexical reading.
Does not say: The rule model is an RDF-Based interpretation. -/
theorem mapped (valid : t.Valid (rdf opt iri tag r).syntaxRules)
    (read : (direct opt).lexical t.datatype t.text = some u) :
    Value (rdf opt iri tag r) (.typed t) u := by
  have name := (direct opt).space_name ((direct opt).lexical_mem read)
  let S := source opt iri tag
  exact ⟨valid,S.code t.datatype,S.entry.mpr ⟨name,rfl⟩,(S.lexical name t.text).trans read⟩

/-- Exclusion.
Says: The data value fails the Table 8 membership test for the given
datatype.
Does not say: The same exclusion holds for rdfs:Literal. -/
theorem outside (proper : a ≠ RDFS.rdfsLiteral) (out : ¬ (direct opt).space a u) :
    ¬ Contains (rdf opt iri tag r) a u := by
  rintro (eq | ⟨k,hk,inValue⟩)
  · exact proper eq
  · let S := source opt iri tag
    obtain ⟨name,rfl⟩ := S.entry.mp hk
    exact out ((S.value name _).mp inValue)

#print axioms literal_valid
#print axioms mapped
#print axioms outside
#print axioms link
#print axioms functional
#print axioms range
#print axioms excluded
end L4Factoidal.OWL.RL.FO.Forward
