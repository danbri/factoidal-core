/-
RDF 1.2 Semantics §§7–9, Candidate Recommendation Draft 10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

Soundness of the range-clash detector for the mandatory strings. Only
assertions supply property extensions. The disjointness argument below
is specific to these three value spaces.
-/
import L4Factoidal.RDF.Spec12Examples
import L4Factoidal.RDF.Entailment
import L4Factoidal.RDFS.ClosureTheorems

namespace L4Factoidal.RDF.Spec12
open L4Factoidal.RDFS

/-! ## Range and subclass assertions -/

private theorem iri_entry {xs : Graph} {s p c : WfIri}
    (h : c ∈ (objectsOf xs (.iri s) p).filterMap (fun o =>
      match o with | .iri d => some d | _ => none)) :
    (⟨.iri s, p, .iri c⟩ : Triple) ∈ xs := by
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.mp h
  cases o <;> simp at e
  subst c
  exact mem_objectsOf ho

private theorem range_type {D : DatatypeMap} {i : DModel D} (hi : Rdfs i)
    {xs : Graph} {a : Assignment i.toModel} (sat : ∀ t ∈ xs, Holds i.toModel a t)
    {p c : WfIri} {x y : i.Carrier} (edge : i.IEXT (i.IS p) x y)
    (member : c ∈ rangeClassesOf xs p) : TypeOf i y c := by
  have asserted {s r o : WfIri} (h : (⟨.iri s, r, .iri o⟩ : Triple) ∈ xs) :
      i.IEXT (i.IS r) (i.IS s) (i.IS o) := by
    obtain ⟨v, ev, ext⟩ := sat _ h
    change some (i.IS o) = some v at ev
    cases Option.some.inj ev
    exact ext
  obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp member
  have ty := hi.range _ _ _ _ (asserted (iri_entry hr)) edge
  rcases List.mem_cons.mp hc with rfl | sub
  · exact ty
  · exact (hi.subClass _ _ (asserted (iri_entry sub))).2.2 y ty

/-! ## Disjointness of strings, language pairs and directional triples -/

/-- Datatype designations themselves are outside these lexical images. -/
private def valueDatatype : Witness.Value → Option WfIri
  | .datatype _ => none
  | .string _ => some xsdString
  | .pair _ _ => some rdfLangString
  | .directed _ _ _ => some rdfDirLangString

private theorem lexical_datatype {l : WfLiteral} {v : Witness.Value}
    (h : Witness.lexical l = some v) : some l.val.datatype = valueDatatype v := by
  unfold Witness.lexical at h
  split at h
  · split at h
    · cases h
      exact congrArg some (by assumption)
    · contradiction
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg some (by assumption)
  split at h
  · cases hl : l.val.langTag <;> cases hd : l.val.direction <;> simp [hl, hd] at h
    subst v
    exact congrArg some (by assumption)
  · contradiction

private theorem string_type {i : DModel Witness.strings} (hi : Rdf i)
    {l : WfLiteral} {y : i.Carrier} {c : WfIri}
    (src : Witness.strings.recognises l.val.datatype)
    (tgt : Witness.strings.recognises c)
    (den : i.IL l = some y) (ty : TypeOf i y c) : l.val.datatype = c := by
  rw [i.denotes l src, Option.map_eq_some_iff] at den
  obtain ⟨v, hv, rfl⟩ := den
  obtain ⟨w, ⟨k, rfl, hk⟩, same⟩ := (hi.typing c tgt _).mp ty
  cases i.inject same
  exact Option.some.inj ((lexical_datatype hv).trans (lexical_datatype hk).symm)

/-- A reported clash for the mandatory datatypes rules out every RDFS
interpretation over the fixed map. No closure hypothesis is required. -/
theorem rangeClash_unsat {xs : Graph}
    (detected : hasRangeClash [xsdString, rdfLangString, rdfDirLangString] xs = true)
    (i : DModel Witness.strings) (hi : Rdfs i) :
    ¬ Satisfies i.toModel (GraphDen.ofList xs) := by
  rintro ⟨a, sat⟩
  obtain ⟨⟨s, p, o⟩, member, clash⟩ := List.any_eq_true.mp detected
  cases o with
  | iri _ | bnode _ | tripleTerm _ _ _ => contradiction
  | literal l =>
    simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem, List.mem_cons,
      List.not_mem_nil, or_false, Bool.not_eq_true'] at clash
    obtain ⟨⟨src, _⟩, c, hc, tgt, miss⟩ := clash
    obtain ⟨v, den, edge⟩ := sat _ member
    have eq := string_type (l := l) hi.toRdf src tgt den
      (range_type (xs := xs) hi sat edge hc)
    have nonnumeric : isNumericDatatype c = false := by
      rcases tgt with rfl | rfl | rfl <;> rfl
    simp [valueInSpace, eq, nonnumeric] at miss

#print axioms rangeClash_unsat

namespace ClashExamples

private def p : WfIri := ⟨"urn:p", rfl⟩
private def c : WfIri := ⟨"urn:c", rfl⟩
private def ranges (d : WfIri) : Triple := ⟨.iri p, rdfsRange, .iri d⟩
private def assertion (l : WfLiteral) : Triple := ⟨.bnode "s", p, .literal l⟩
private def clash := hasRangeClash [xsdString, rdfLangString, rdfDirLangString]

#guard clash [ranges rdfLangString, assertion (Literal.string "yes")]
#guard clash [ranges rdfDirLangString, assertion (Literal.langString "yes" "en")]
#guard clash [assertion (Literal.dirLangString "yes" "en" .ltr), ranges c,
  ⟨.iri c, rdfsSubClassOf, .iri xsdString⟩]
#guard !clash [ranges rdfDirLangString, assertion (Literal.dirLangString "yes" "en" .ltr)]
-- A triple term mentioning the same edge does not assert it.
#guard !clash [ranges rdfLangString,
  ⟨.iri c, p, .tripleTerm (.bnode "s") p (.literal (Literal.string "yes"))⟩]

end ClashExamples

end L4Factoidal.RDF.Spec12
