/-
OWL 2 Structural Specification §§4.1–4.8 and Direct Semantics §2.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps

Discharge the map obligations of the Direct reasoning clients using
one shared interpretation of the standard datatypes. Only the pattern
client depends on the agreement of the external pattern parameter
with the fragment used by that client. The document's scope, including
the denotation of all logical literals, remains a separate obligation.
-/
import L4Factoidal.OWL.VerifiedDirect
import L4Factoidal.OWL.RdfBased.JointPatterns

namespace L4Factoidal.OWL
open L4Factoidal.RDF DS

namespace RdfBased.JointDatatypes
open Assembly BoundFacetSpaces

variable (o : Options)

/-- Extending the text facets leaves the old primitive spaces intact,
including the shared text values of xsd:string and rdf:PlainLiteral. -/
private theorem preserved {t : WfIri} {k : Primitive.Kind}
    (active : Primitive.kind t = some k) :
    (core o).names t ∧ (core o).space t = (Time.witness o.tags).space t := by
  by_cases text : t = xsdString ∨ t = rdfPlainLiteral
  · refine ⟨(strings o).name text,?_⟩
    funext x
    apply propext
    exact ((strings o).space text).trans
      ((Time.pattern_laws o.tags).strings.space text).symm
  · have ordinary : Ordinary t := by
      unfold Primitive.kind at active
      split at active
      · exact .inl (by assumption)
      split at active
      · exact .inr (.inr (.inr (by assumption)))
      contradiction
    exact ⟨(preserves o).name _ ordinary,(preserves o).space _ ordinary⟩

private theorem corePrimitive : Primitive.Disjoint (core o) where
  name h := (preserved o h).1
  apart := by
    intro t u a b ht hu ne x
    rw [(preserved o ht).2,(preserved o hu).2]
    exact (Time.primitive_agreement o.tags Floating.reference).apart ht hu ne x
  strings := ⟨strings o⟩
  numbers := ⟨_,(agrees o).1.real⟩
  booleans := (agrees o).2.2

theorem primitive : Primitive.Disjoint (direct o) :=
  (corePrimitive o).lift (inclusion o)

/-- A putative witness to the pattern laws cannot freely choose an
encoding for legal strings. The lexical map fixes those values. -/
private theorem encoding (L : Pattern.Laws (direct o)) {s : String} (hs : Strings.Text s) :
    L.strings.encode (.text s) = Input.embed o.xml (encode (.text s)) := by
  exact Option.some.inj ((L.strings.value_string hs).symm.trans
    (((strings o).lift (inclusion o)).value_string hs))

/-- Exact requirement of the pattern checker on this map. Its fragment
leaves the meanings of all other regular expressions unconstrained. -/
theorem patterns_iff : Nonempty (Pattern.Laws (direct o)) ↔ Supports o.patterns := by
  refine ⟨?_,fun h => ⟨patterns o h⟩⟩
  rintro ⟨L⟩
  have legal (q : Pattern.Form) (hq : q.legal) :
      o.patterns.legal (String.ofList q.render) := by
    have h := L.allowed hq
    rw [Pattern.bound,encoding o L (Pattern.Form.text hq)] at h
    have ht : TextFamilies.Textual xsdString := by decide
    have args := ((inclusion o).facetSpace_apply (t := xsdString) (.inr ht) _ _).mp h
    simp only [core,TextFamilies.enrich,if_neg (TextFamilies.apart ht)] at args
    rcases args.2 with ⟨len,_⟩ | ⟨_,s,hs,eq⟩ | ⟨bad,_⟩
    · exact ((by decide : ¬ Struct.DL.DatatypeVocabulary.Length Pattern.iri.val) len).elim
    · exact Strings.Value.text.inj (raw _ _ eq) ▸ hs
    · exact ((by decide : xsdString ≠ rdfPlainLiteral) bad).elim
  refine ⟨legal,?_⟩
  intro q hq s hs
  have test := L.facet hq hs
  rw [Pattern.bound,encoding o L (Pattern.Form.text hq),encoding o L hs,
    (inclusion o).facet,pattern_test o (legal q hq)] at test
  exact test

end RdfBased.JointDatatypes

open RdfBased.JointDatatypes
variable (o : Options)

/-- The requirement disappears for every constructor apart from
pattern evidence. In particular the floating and time certificates
share one map with the text, Boolean and numeric certificates. -/
theorem DatatypeCheck.Evidence.joint_iff (ev : DatatypeCheck.Evidence) :
    ev.requires (direct o) ↔ (ev = .patternClash → Supports o.patterns) := by
  cases ev <;> simp only [DatatypeCheck.Evidence.requires,reduceCtorEq,
    false_implies,true_implies,iff_true] <;> first
    | exact patterns_iff o
    | exact boolean o
    | exact ⟨_,numeric o⟩
    | exact ⟨(strings o).lift (inclusion o)⟩
    | exact primitive o
    | exact ⟨_,_,floating o⟩
    | exact ⟨_,time o⟩
    | trivial

theorem DatatypeCheck.Evidence.standard (ev : DatatypeCheck.Evidence)
    (p : Supports o.patterns) : ev.requires (direct o) :=
  (ev.joint_iff o).mpr (fun _ => p)

namespace Mapping.Resolve

theorem Direct.Evidence.joint_iff (ev : Direct.Evidence) :
    ev.requires (direct o) ↔
      (ev = .existing (.conditional .patternClash) → Supports o.patterns) := by
  rcases ev with (e | e) | _
  · simp [Direct.Evidence.requires,DirectCheck.Evidence.requires]
  · simpa only [Direct.Evidence.requires,DirectCheck.Evidence.requires,
      Direct.Evidence.existing.injEq,DirectCheck.Evidence.conditional.injEq] using e.joint_iff o
  · simp [Direct.Evidence.requires]

/-- The XML component is injective for every supplied XML syntax.
This fact does not certify any particular lexical form as canonical. -/
theorem Verified.Additional.joint {xs : List Struct.Axiom} {goal : Option (List Struct.Axiom)}
    (e : Verified.Additional xs goal) : e.requires (direct o) := by
  cases e with
  | general => exact True.intro
  | xml => exact (RdfBased.JointDatatypes.xml o (fun _ => True) o.tags.langtag .published).injective

end Mapping.Resolve

#print axioms RdfBased.JointDatatypes.primitive
#print axioms RdfBased.JointDatatypes.patterns_iff
#print axioms DatatypeCheck.Evidence.joint_iff
#print axioms DatatypeCheck.Evidence.standard
#print axioms Mapping.Resolve.Direct.Evidence.joint_iff
#print axioms Mapping.Resolve.Verified.Additional.joint

end L4Factoidal.OWL
