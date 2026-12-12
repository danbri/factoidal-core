/-
RDF 1.1 Semantics §§7–8. Relate the independent lexical table and
truth clauses to two small pieces of the executable entailment path.
The positive rdfD1 result does not assume that the engine found a match.
-/
import L4Factoidal.RDF.Spec11Examples
import L4Factoidal.RDF.Entailment

namespace L4Factoidal.RDF.Spec11
open L4Factoidal.RDFS

/-- §8.1.1. The same witness must satisfy both occurrences of the new
blank node. A subject blank node has to retain its old assignment. -/
theorem rdfD1 {D : DatatypeMap} {g : Graph11} {s : Subject} {p : WfIri}
    {l : WfLiteral} (b : BNodeId) (fresh : s ≠ .bnode b)
    (premise : (⟨s, p, .literal l⟩ : Triple) ∈ g.val)
    (known : D.recognises l.val.datatype) :
    Entails D Rdf g ⟨[⟨s, p, .bnode b⟩, ⟨.bnode b, rdfType, .iri l.val.datatype⟩], rfl⟩ := by
  intro i hi h
  obtain ⟨a, ha⟩ := h
  obtain ⟨hd, ht⟩ := ha _ premise
  obtain ⟨v, hv⟩ := hd known
  have dir : l.val.direction = none := by
    have ok := List.all_eq_true.mp g.property _ premise
    exact Option.isNone_iff_eq_none.mp ok
  have ty : TypeOf i (i.iLit l) l.val.datatype :=
    (hi.typing _ known _).mpr ⟨v, D.mapsTo l v dir hv, (i.denotes l v known hv).symm⟩
  let a' : BnodeAssignment i.idom := fun x => if x = b then i.iLit l else a x
  have he : denotSubject i.toInterp a' s = denotSubject i.toInterp a s := by
    cases s with
    | iri _ => rfl
    | bnode x =>
      have ne : x ≠ b := fun h => fresh (congrArg Subject.bnode h)
      exact if_neg ne
  refine ⟨a', ?_⟩
  intro t hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · refine ⟨True.intro, ?_⟩
    change i.iext (i.iIri p) (denotSubject i.toInterp a' s) (a' b)
    rw [he, show a' b = i.iLit l from if_pos rfl]
    exact ht
  · refine ⟨True.intro, ?_⟩
    change TypeOf i (a' b) l.val.datatype
    rwa [show a' b = i.iLit l from if_pos rfl]

theorem boolean_map_agrees (s : String) : XSD.parseBooleanLex s = boolean s := by
  unfold XSD.parseBooleanLex boolean
  split <;> rename_i h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> rfl
  · split
    · rename_i h'
      simp only [Bool.or_eq_true, beq_iff_eq] at h'
      rcases h' with rfl | rfl <;> rfl
    · rename_i h'
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h h'
      split <;> simp_all

/-- A successful boolean comparison implies equality of values in
every model of the sample map. Scope includes all lexical strings. -/
theorem boolean_comparison_sound (i : DModel stringsBool) (u v : WfLiteral)
    (ok : booleanValueEq [xsdBoolean] u.val v.val = true) :
    Defined stringsBool (.literal u) ∧ Defined stringsBool (.literal v) ∧
      i.iLit u = i.iLit v := by
  simp only [booleanValueEq, Bool.and_eq_true, beq_iff_eq, boolean_map_agrees] at ok
  obtain ⟨⟨⟨hu,hv⟩,_⟩,eq⟩ := ok
  cases eu : boolean u.val.lexicalForm <;> cases ev : boolean v.val.lexicalForm <;>
    simp [eu, ev] at eq
  rename_i x y
  subst y
  have lex (l : WfLiteral) (ht : l.val.datatype = xsdBoolean)
      (he : boolean l.val.lexicalForm = some x) :
      stringsBool.lexical l = some (Value.bool x) := by
    simp only [stringsBool, sampleLexical, ht, show (xsdBoolean == xsdString) = false from rfl,
      show (xsdBoolean == rdfLangString) = false from rfl, beq_self_eq_true, he]
    rfl
  have a := lex u hu eu
  have b := lex v hv ev
  exact ⟨fun _ => ⟨_, a⟩, fun _ => ⟨_, b⟩,
    (i.denotes u _ (.inr (.inr hu)) a).trans (i.denotes v _ (.inr (.inr hv)) b).symm⟩

def fact (s p : WfIri) (l : WfLiteral) (h : l.val.direction = none) : Graph11 :=
  ⟨[⟨.iri s, p, .literal l⟩], by simp [Graph.isRdf11, Term.isRdf11, h]⟩

theorem boolean_entails (s p : WfIri) (u v : WfLiteral)
    (hu : u.val.direction = none) (hv : v.val.direction = none)
    (h : booleanValueEq [xsdBoolean] u.val v.val = true) :
    Entails stringsBool (fun _ => True) (fact s p u hu) (fact s p v hv) := by
  intro i _ hg
  obtain ⟨a, ha⟩ := hg
  obtain ⟨_, defined, eq⟩ := boolean_comparison_sound i u v h
  refine ⟨a, ?_⟩
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  refine ⟨defined, ?_⟩
  change i.iext (i.iIri p) (i.iIri s) (i.iLit v)
  rw [← eq]
  exact (ha ⟨.iri s,p,.literal u⟩ (List.mem_singleton.mpr rfl)).2

-- The earlier two-point countermodel is impossible in the dated theory.
example (s p : WfIri) : Entails stringsBool Rdf (fact s p (Literal.string "s") rfl)
    ⟨[⟨.iri s, p, .bnode "x"⟩, ⟨.bnode "x", rdfType, .iri xsdString⟩], rfl⟩ :=
  rdfD1 (s := .iri s) (p := p) (l := Literal.string "s") "x" (by simp)
    (List.mem_singleton.mpr rfl) (.inl rfl)

#print axioms rdfD1
#print axioms boolean_entails
end L4Factoidal.RDF.Spec11
