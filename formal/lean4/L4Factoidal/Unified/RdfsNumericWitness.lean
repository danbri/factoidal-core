/-
A non-vacuity control for the combined RDFS+D bundle.

RDF 1.1 Semantics §7 identifies "25"^^xsd:integer with
"25.0"^^xsd:decimal when both datatypes are recognised. Neither a
decimal range nor the datatype clauses may render this input inconsistent.

This finite interpretation only witnesses the selected conditions in
RdfsSchema. It is not a full RDF datatype map. The recognised list is
nonempty and also supplies the RDFS datatype predicate.
-/
import L4Factoidal.Unified.RdfsSchema

namespace L4Factoidal.Unified.RdfsNumericWitness

open RDF RDFS

def datatypes := withMinimalD [xsdInteger, xsdDecimal]
def recognised : DatatypeSet := fun d => d ∈ datatypes
def p : WfIri := ⟨"https://example.org/p", rfl⟩
def a : WfIri := ⟨"https://example.org/a", rfl⟩
def n : WfLiteral := ⟨⟨"25", xsdInteger, none, none⟩, rfl⟩
def graph : Graph := [⟨.iri p, rdfsRange, .iri xsdDecimal⟩, ⟨.iri a, p, .literal n⟩]

/- Only 'blocked' can never be an object. It still has rdf:type
rdfs:Resource. 'all' is both the universal class and a super-property
of every active property. 'order' gives exactly reflexivity and the
links to this top element. No property has a textual datatype range. -/
private inductive Tag where
  | all | order | range | ordinary | text | blocked
  deriving DecidableEq

open Tag

private def name (d : WfIri) : Tag :=
  if d == rdfType || d == rdfsMember || d == rdfsResource || d == rdfsLiteral then all
  else if d == rdfsSubPropertyOf || d == rdfsSubClassOf then order
  else if d == rdfsRange then range
  else if d == xsdString || d == rdfLangString then text
  else ordinary

private theorem active (d : WfIri) : name d ≠ blocked := by
  unfold name
  repeat' first | split | decide

private def ext (r x y : Tag) : Prop :=
  match r with
  | blocked => False
  | all => y = all ∨ x ≠ blocked ∧ y ≠ blocked
  | order => x ≠ blocked ∧ (y = x ∨ y = all)
  | range => x ≠ blocked ∧ y ≠ blocked ∧ y ≠ text
  | ordinary | text => x ≠ blocked ∧ y ≠ blocked ∧ (x = all → y = all)

private theorem valid {r x y : Tag} (h : ext r x y) :
    r ≠ blocked ∧ y ≠ blocked ∧ (x = blocked → r = all ∧ y = all) := by
  cases r <;> simp [ext] at * <;> grind

private theorem top {r x y : Tag} (h : ext r x y) : ext all x y := by
  by_cases hx : x = blocked
  · exact Or.inl ((valid h).2.2 hx).2
  · exact Or.inr ⟨hx, (valid h).2.1⟩

private theorem transitive {x y z : Tag} (h : ext order x y) (h' : ext order y z) :
    ext order x z := by
  simp [ext] at *
  grind

private theorem typed {x : Tag} (h : x ≠ blocked) : ext all x ordinary :=
  Or.inr ⟨h, by decide⟩

private theorem typed_active {x : Tag} (h : ext all x ordinary) : x ≠ blocked :=
  (h.resolve_left (by decide)).1

private def lit (l : WfLiteral) : Tag :=
  if isNumericDatatype l.val.datatype && (numericValue? l.val).isSome then ordinary else blocked

private def model : Interp where
  idom := Tag
  idomWit := ordinary
  iIri := name
  iLit := lit
  iTt := fun _ _ _ => blocked
  iext := ext

private instance (r x y : Tag) : Decidable (ext r x y) := by
  cases r <;> unfold ext <;> infer_instance

private def row : Triple → Bool
  | ⟨.iri s, r, .iri o⟩ => decide (ext (name r) (name s) (name o))
  | _ => false

private theorem holds (σ : BnodeAssignment model.idom) {t : Triple}
    (h : row t = true) : TripleHolds model σ t := by
  obtain ⟨s, r, o⟩ := t
  cases s <;> cases o <;> simp only [row, decide_eq_true_eq, Bool.false_eq_true] at h
    <;> first | contradiction | exact h

private theorem axiomsRdf : CondRdfAxioms model := by
  intro σ t ht
  rcases ht with ht | ⟨i, _, rfl⟩
  · exact holds σ (List.all_eq_true.mp (show RDF.rdfAxiomaticTriples.all row = true by decide) t ht)
  · exact typed (active i)

private theorem axiomsRdfs : CondRdfsAxioms model := by
  intro σ t ht
  rcases ht with ht | ⟨i, _, h⟩
  · exact holds σ (List.all_eq_true.mp (show RDF.rdfsAxiomaticTriples.all row = true by decide) t ht)
  · rcases h with rfl | rfl | rfl
    · exact typed (active i)
    · exact ⟨active i, show all ≠ blocked by decide, fun _ => rfl⟩
    · exact ⟨active i, show all ≠ blocked by decide, show all ≠ text by decide⟩

private theorem rdfs : RdfsConditions recognised model := by
  refine ⟨⟨fun _ _ _ h => typed (valid h).1, axiomsRdf⟩, ?_, ?_,
    fun u _ => typed (active u), fun u _ => typed (active u), fun _ => Or.inl rfl, ?_,
    fun _ _ _ => transitive, fun _ h => ⟨typed_active h, Or.inl rfl⟩, ?_, ?_,
    fun _ _ _ => transitive, fun _ h => ⟨typed_active h, Or.inl rfl⟩, ?_,
    fun _ h => ⟨typed_active h, Or.inr rfl⟩, fun _ h => ⟨typed_active h, Or.inr rfl⟩,
    fun _ h => ⟨typed_active h, Or.inr rfl⟩, axiomsRdfs⟩
  · intro r c x y hd h
    change ext ordinary r c at hd
    by_cases hx : (x : Tag) = blocked
    · exact Or.inl (hd.2.2 ((valid h).2.2 hx).1)
    · exact Or.inr ⟨hx, hd.2.1⟩
  · intro r c x y hr h
    exact Or.inr ⟨(valid h).2.1, hr.2.1⟩
  · intro a b x y h ht
    change ext order a b at h
    rcases h.2 with rfl | he
    · exact ht
    · rw [he]; exact top ht
  · intro a b h
    change ext order a b at h
    exact ⟨typed h.1, typed (valid h).2.1⟩
  · intro a b x h ht
    change ext order a b at h
    rcases h.2 with rfl | he
    · exact ht
    · exact Or.inl he
  · intro a b h
    change ext order a b at h
    exact ⟨typed h.1, typed (valid h).2.1⟩


private theorem lit_eq {l m : WfLiteral} (h : literalValueEq datatypes l.val m.val = true) :
    lit l = lit m := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have eq : Term.literal l = Term.literal m := Term.eq_of_eqb h
    cases eq
    rfl
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hl, hm⟩, _⟩, _⟩, hv⟩ := h
    cases h₁ : numericValue? l.val <;> cases h₂ : numericValue? m.val <;>
      simp [h₁, h₂] at hv <;> simp [lit, hl, hm, h₁, h₂]
  · simp only [booleanValueEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hl, hm⟩, _⟩, _⟩ := h
    simp [lit, hl, hm, show isNumericDatatype xsdBoolean = false by decide]

private theorem dcond : DInterpCond datatypes model := by
  refine ⟨fun _ _ => lit_eq, ?_⟩
  intro t h σ r x ht
  have ok : denotTerm model σ t ≠ blocked := (valid ht).2.1
  cases t with
  | iri _ | bnode _ => contradiction
  | tripleTerm _ _ _ => exact ok rfl
  | literal l =>
    change literalIllFormed datatypes l.val || false = true at h
    change lit l ≠ blocked at ok
    have good : isNumericDatatype l.val.datatype = true ∧ (numericValue? l.val).isSome = true := by
      unfold lit at ok
      split at ok
      · exact Bool.and_eq_true_iff.mp (by assumption)
      · contradiction
    simp [literalIllFormed, good.1] at h
    have present := good.2
    simp [h.2] at present

private theorem drange : DRangeCond datatypes model := by
  intro c hc l hex r x hr ht
  have ok : lit l ≠ blocked := (valid ht).2.1
  have numeric : isNumericDatatype l.val.datatype = true := by
    unfold lit at ok
    split at ok
    · exact (Bool.and_eq_true_iff.mp (by assumption)).1
    · contradiction
  have fam : valueFamily l.val.datatype = some .decimal := by
    simp only [isNumericDatatype, Bool.or_eq_true, beq_iff_eq] at numeric
    rcases numeric with (h | h) | h <;> rw [h] <;> decide
  change c ∈ [xsdInteger, xsdDecimal, xsdString, rdfLangString] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  change ext range r (name c) at hr
  rcases hc with rfl | rfl | rfl | rfl
  · exact hex.2.2.2 (fam.trans (by decide))
  · exact hex.2.2.2 (fam.trans (by decide))
  · exact hr.2.2 (by decide)
  · exact hr.2.2 (by decide)

private theorem sat : Satisfies model graph := by
  refine ⟨fun _ => ordinary, ?_⟩
  intro t h
  simp only [graph, GraphDen.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · change ext range ordinary ordinary
    decide
  · change ext ordinary ordinary ordinary
    decide

theorem satisfies_numeric_overlap :
    ∃ i : Interp, RdfsDInterpCond recognised datatypes i ∧ Satisfies i graph :=
  ⟨model, ⟨rdfs, dcond, drange⟩, sat⟩

theorem no_explosion : ¬ RdfsDEntailsMt recognised datatypes graph [unsatTriple] := by
  intro h
  obtain ⟨σ, hσ⟩ := h model ⟨rdfs, dcond, drange⟩ sat
  have bad := hσ _ (List.mem_singleton.mpr rfl)
  change ext ordinary ordinary blocked at bad
  exact bad.2.1 rfl

#guard !rdfsDInconsistent graph datatypes
#guard !regimeInconsistent .rdfs datatypes graph
#print axioms satisfies_numeric_overlap
#print axioms no_explosion

end L4Factoidal.Unified.RdfsNumericWitness
