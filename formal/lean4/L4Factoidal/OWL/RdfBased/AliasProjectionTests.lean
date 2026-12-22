/-
RDF Concepts (2004) §6.5. A projection to the shared term carrier
can identify two statements in the same graph. The weaker guard
therefore needs evidence about every reading, including their union.
-/
import L4Factoidal.OWL.RdfBased.AliasProjection

namespace L4Factoidal.OWL.RdfBased.AliasProjection.Tests
open L4Factoidal.RDF Spec2004

private def p : WfIri := ⟨"urn:p",rfl⟩
private def row (o : Term) : Triple := ⟨.bnode "b",p,o⟩
private def string (s : String) := row (.literal (Literal.string s))
private def bare (s : String) : Statement := ⟨.bnode "b",p,.plain ⟨s,none⟩⟩
private def typed (s : String) : Statement := ⟨.bnode "b",p,.typed ⟨s,xsdString⟩⟩

private def Reads (t : Triple) (g : Graph2004) :=
  ∃ pg : g.Projectable, g.project pg = .ofList [t]

private theorem reading {t : Triple} {g : Graph2004} (nonempty : ∃ a, g a)
    (projects : ∀ a, g a → ∃ ha : a.o.Projectable, a.project ha = t) : Reads t g := by
  have pg : g.Projectable := fun a h => (projects a h).choose
  refine ⟨pg, GraphDen.ext fun u => ?_⟩
  rw [Graph2004.mem_project_iff, GraphDen.mem_ofList, List.mem_singleton]
  constructor
  · rintro ⟨a,h,rfl⟩
    exact (projects a h).choose_spec
  · rintro rfl
    obtain ⟨a,h⟩ := nonempty
    exact ⟨a,h,(projects a h).choose_spec⟩

/-- The string can originate from a plain statement, a typed one,
or both together. These are three distinct RDF 2004 graphs. -/
theorem string_readings (s : String) :
    let a := Graph2004.singleton (bare s)
    let b := Graph2004.singleton (typed s)
    compatible [string s] = true ∧ supported [string s] = false ∧
    a ≠ b ∧ a ≠ a.union b ∧ b ≠ a.union b ∧
    Reads (string s) a ∧ Reads (string s) b ∧ Reads (string s) (a.union b) := by
  intro a b
  have plain : ∀ t, a t → ∃ h : t.o.Projectable, t.project h = string s := by
    intro t ht
    have e : t = bare s := ht
    subst t
    exact ⟨True.intro,rfl⟩
  have explicit : ∀ t, b t → ∃ h : t.o.Projectable, t.project h = string s := by
    intro t ht
    have e : t = typed s := ht
    subst t
    exact ⟨⟨(by decide : xsdString ≠ rdfLangString),
      (by decide : xsdString ≠ rdfDirLangString)⟩,rfl⟩
  have ne : bare s ≠ typed s := fun e => (Object.string_collision s).1 (congrArg Statement.o e)
  refine ⟨?_,?_,?_,?_,?_,reading ⟨_,rfl⟩ plain,reading ⟨_,rfl⟩ explicit,?_⟩
  · change compatible [string ""] = true
    decide +kernel
  · change supported [string ""] = false
    decide +kernel
  · intro eq
    exact ne (show b (bare s) from eq ▸ (show a (bare s) from rfl))
  · intro eq
    have ht : a.union b (typed s) := .inr rfl
    exact Ne.symm ne (show a (typed s) from eq.symm ▸ ht)
  · intro eq
    have ht : a.union b (bare s) := .inl rfl
    exact ne (show b (bare s) from eq.symm ▸ ht)
  · exact reading ⟨bare s,.inl rfl⟩ fun t ht => ht.elim (plain t) (explicit t)

/-- A graph presentation can be reversed and doubled in either mode. -/
theorem reorder (xs : List Triple) :
    compatible (xs.reverse ++ xs.reverse) = compatible xs ∧
    supported (xs.reverse ++ xs.reverse) = supported xs := by
  have same : ∀ t, t ∈ xs.reverse ++ xs.reverse ↔ t ∈ xs := by simp
  exact ⟨compatible_congr same,supported_congr same⟩

private def dtInt : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#int",rfl⟩
private def dtNat : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#nonNegativeInteger",rfl⟩
private def usable := [
  row (.bnode "b"),
  row (.iri p),
  row (.literal ⟨⟨"1",dtInt,none,none⟩,rfl⟩),
  row (.literal ⟨⟨"500",dtNat,none,none⟩,rfl⟩),
  row (.literal ⟨⟨"abc",rdfLangString,some "en-gb",none⟩,rfl⟩),
  row (.literal ⟨⟨"invalid integer",xsdInteger,none,none⟩,rfl⟩)]

#guard supported usable && compatible usable
#guard compatible [] && supported []
#guard compatible (string "abc" :: usable) && !supported (string "abc" :: usable)
#guard !compatible [row (.literal ⟨⟨"abc",rdfLangString,some "en-",none⟩,rfl⟩)]
#guard !compatible [row (.literal ⟨⟨"abc",rdfLangString,some "",none⟩,rfl⟩)]
#guard !compatible [row (.literal ⟨⟨"abc",rdfDirLangString,some "en",some .rtl⟩,rfl⟩)]
#guard !compatible [row (.tripleTerm (.bnode "b") p (.iri p))]

private def bad : WfIri := ⟨"urn:with space",rfl⟩
#guard !compatible [row (.iri bad)]
#guard !compatible [⟨.iri bad,p,.bnode "b"⟩]
#guard !compatible [⟨.bnode "b",bad,.bnode "b"⟩]
#guard !compatible [row (.literal ⟨⟨"a",bad,none,none⟩,rfl⟩)]

#print axioms string_readings
#print axioms reorder

end L4Factoidal.OWL.RdfBased.AliasProjection.Tests
