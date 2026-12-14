/-
OWL 2 Structural Specification §4.4 and Direct Semantics §§2.1–2.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Boolean_Values
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#boolean

A datatype map may contain a subset of the OWL 2 datatypes. Here the
reference map contains just xsd:boolean. We also state agreement on
this datatype for larger maps and prove consequences without fixing
the rest of the map, the data domain, or the object domain.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.BooleanSemantics
open L4Factoidal.RDF DS

/-- The XSD 1.1 lexical mapping on lexical forms, before any choice of
a canonical spelling. There are two values and four lexical forms. -/
def lexical (s : String) : Option Bool :=
  if s = "true" ∨ s = "1" then some true
  else if s = "false" ∨ s = "0" then some false
  else none

theorem lexical_iff (s : String) (b : Bool) :
    lexical s = some b ↔
      (b = true ∧ (s = "true" ∨ s = "1")) ∨ (b = false ∧ (s = "false" ∨ s = "0")) := by
  unfold lexical
  split
  · next h => rcases h with rfl | rfl <;> cases b <;> decide
  · split
    · next h => rcases h with rfl | rfl <;> cases b <;> decide
    · next h k => simp [h, k]

variable {V Obj Data : Type}

/-- Transport the reference datatype to a common carrier via e.
Agreement below requires e to be an embedding. OWL 2 specifies no
normative constraining facets for xsd:boolean. -/
def fragment (e : Bool → V) : DatatypeMap V where
  names t := t = xsdBoolean
  space t y := t = xsdBoolean ∧ ∃ b, e b = y
  lexical t s := if t = xsdBoolean then (lexical s).map e else none
  facetSpace _ _ _ := False
  facet _ _ _ := False
  excludesLiteral := by decide
  space_name h := h.1
  lexical_mem := by
    intro t s y h
    split at h
    · next eq =>
      refine ⟨eq, ?_⟩
      cases eqv : lexical s with
      | none => simp [eqv] at h
      | some b => exact ⟨b, by simpa [eqv] using h⟩
    · contradiction
  facet_name h := h.elim

def booleanMap : DatatypeMap Bool := fragment id

/-- §2.1 agreement, with explicit inclusion of xsd:boolean. This rules
out vacuous agreement by a map omitting the datatype altogether. -/
structure Agrees (D : DatatypeMap V) (e : Bool → V) : Prop where
  injective : ∀ {b c}, e b = e c → b = c
  name : D.names xsdBoolean
  agreement : D.AgreesWith (fragment e)

theorem agrees : Agrees booleanMap id :=
  ⟨fun eq => eq, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩⟩

variable {D : DatatypeMap V} {e : Bool → V} {v : Vocabulary D}

theorem Agrees.space (h : Agrees D e) (y : V) :
    D.space xsdBoolean y ↔ ∃ b, e b = y := by
  rw [(h.agreement _ h.name rfl).1]
  exact and_iff_right rfl

theorem Agrees.lexical_eq (h : Agrees D e) (s : String) :
    D.lexical xsdBoolean s = (lexical s).map e := by
  rw [(h.agreement _ h.name rfl).2.1]
  simp [fragment]

theorem Agrees.no_facet (h : Agrees D e) (f : WfIri) (y : V) :
    ¬ D.facetSpace xsdBoolean f y := by
  rw [(h.agreement _ h.name rfl).2.2.1]
  exact id

variable (h : Agrees D e) (I : Interpretation v Obj Data)
include h

theorem datatype_iff (y : Data) :
    I.datatype xsdBoolean y ↔ ∃ b, I.embed (e b) = y := by
  rw [I.agrees _ h.name]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨b, rfl⟩ := (h.space z).mp hz
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨e b, (h.space _).mpr ⟨b, rfl⟩, rfl⟩

theorem embed_injective {b c : Bool} (eq : I.embed (e b) = I.embed (e c)) : b = c :=
  h.injective (I.injective ((h.space _).mpr ⟨b, rfl⟩) ((h.space _).mpr ⟨c, rfl⟩) eq)

variable {p : WfIri} {x : Obj}

private theorem filler_iff (y : Data) :
    I.dataFillers x p (some (.datatype xsdBoolean)) y ↔
      I.dp p x y ∧ ∃ b, I.embed (e b) = y := by
  simp [Interpretation.dataFillers, Interpretation.range, datatype_iff h I]

/-- The lower bound alone forces both Boolean values. Extra data values
in the property extension need not themselves be Booleans. -/
theorem min_two
    (hx : I.expr (.dataMinCard 2 p (some (.datatype xsdBoolean))) x) (b : Bool) :
    I.dp p x (I.embed (e b)) := by
  rw [Interpretation.expr] at hx
  obtain ⟨f, inj, mem⟩ := hx
  obtain ⟨h₀, a, ha⟩ := (filler_iff h I _).mp (mem 0)
  obtain ⟨h₁, c, hc⟩ := (filler_iff h I _).mp (mem 1)
  have ne : a ≠ c := by
    rintro rfl
    exact absurd (inj 0 1 (ha.symm.trans hc)) (by decide)
  have cover : ∀ a b c : Bool, a ≠ c → b = a ∨ b = c := by decide
  rcases cover a b c ne with rfl | rfl
  · exact ha.symm ▸ h₀
  · exact hc.symm ▸ h₁

theorem exact_two
    (hx : I.expr (.dataExactCard 2 p (some (.datatype xsdBoolean))) x) (b : Bool) :
    I.dp p x (I.embed (e b)) := by
  rw [Interpretation.expr] at hx
  apply min_two h I _ b
  rw [Interpretation.expr]
  exact hx.1

/-- A Boolean literal in VLT denotes one of these values irrespective
of which spelling represents it. -/
theorem exact_two_literal
    (hx : I.expr (.dataExactCard 2 p (some (.datatype xsdBoolean))) x)
    {l : WfLiteral} (dt : (literalTerm l).1 = xsdBoolean) (ok : v.literals l) :
    I.dp p x (I.literal l) := by
  obtain ⟨y, hy⟩ := ok
  have hy' := DatatypeMap.value_mem hy
  rw [dt] at hy'
  obtain ⟨b, rfl⟩ := (h.space y).mp hy'
  rw [I.literal_of_value hy]
  exact exact_two h I hx b

/-- The upper bound on Boolean fillers holds even for a data property
whose full extension has arbitrarily many distinct values. -/
theorem at_most_two (p : WfIri) (x : Obj) :
    I.expr (.dataMaxCard 2 p (some (.datatype xsdBoolean))) x := by
  rw [Interpretation.expr]
  rintro ⟨f, inj, mem⟩
  obtain ⟨_, a, ha⟩ := (filler_iff h I _).mp (mem 0)
  obtain ⟨_, b, hb⟩ := (filler_iff h I _).mp (mem 1)
  obtain ⟨_, c, hc⟩ := (filler_iff h I _).mp (mem 2)
  have collide : ∀ a b c : Bool, a = b ∨ b = c ∨ a = c := by decide
  rcases collide a b c with rfl | rfl | rfl
  · exact absurd (inj 0 1 (ha.symm.trans hb)) (by decide)
  · exact absurd (inj 1 2 (hb.symm.trans hc)) (by decide)
  · exact absurd (inj 0 2 (ha.symm.trans hc)) (by decide)

theorem exact_two_iff :
    I.expr (.dataExactCard 2 p (some (.datatype xsdBoolean))) x ↔
      ∀ b, I.dp p x (I.embed (e b)) := by
  refine ⟨exact_two h I, fun both => ?_⟩
  have upper := at_most_two h I p x
  rw [Interpretation.expr] at upper
  rw [Interpretation.expr]
  refine ⟨⟨fun i => I.embed (e (i == 0)), ?_, ?_⟩, upper⟩
  · have distinguish : ∀ i j : Fin 2, (i == 0) = (j == 0) → i = j := by decide
    exact fun i j eq => distinguish i j (embed_injective h I eq)
  · exact fun i => (filler_iff h I _).mpr ⟨both _, i == 0, rfl⟩

omit h in
/-- A one-object interpretation for a carrier containing a Boolean.
Ordinary classes contain the object. Ordinary data properties have
exactly the Boolean range. -/
def witness (v : Vocabulary D) (e : Bool → V) : Interpretation v Unit V where
  objNonempty := ⟨()⟩
  defaultData := e false
  embed := id
  injective _ _ eq := eq
  cls c _ := c ≠ DS.nothing
  obj r _ _ := r = topObject
  dp q _ y := q = topData ∨ (q ≠ bottomData ∧ D.space xsdBoolean y)
  named _ := ()
  anonymous _ := ()
  datatype t y := t = rdfsLiteral ∨ D.space t y
  isNamed _ := True
  thing _ := by decide
  nothing _ h := h rfl
  topObject _ _ := rfl
  bottomObject _ _ := by decide
  topData _ _ := .inl rfl
  bottomData _ _ := by simp [show bottomData ≠ topData by decide]
  literalTop _ := .inl rfl
  agrees t ht y := by
    have ne : t ≠ rdfsLiteral := fun eq => D.excludesLiteral (eq ▸ ht)
    simp [ne]
  named_mem _ _ := trivial

theorem witness_exact (v : Vocabulary D) (hp : p ≠ bottomData) (x : Unit) :
    (witness v e).expr (.dataExactCard 2 p (some (.datatype xsdBoolean))) x := by
  rw [exact_two_iff h]
  exact fun b => .inr ⟨hp, (h.space _).mpr ⟨b, rfl⟩⟩

/-- The cardinality premise itself has a model for every property except
owl:bottomDataProperty. Vocabulary membership is checked separately. -/
theorem satisfiable (v : Vocabulary D) (hp : p ≠ bottomData)
    (i : Struct.Individual) (anns : List Struct.Annotation) :
    Satisfiable v (fun a => a =
      .classAssertion anns (.dataExactCard 2 p (some (.datatype xsdBoolean))) i) := by
  refine ⟨Unit, V, witness v e, (witness v e).satisfies_model ?_⟩
  rintro _ rfl
  exact witness_exact h v hp _

#print axioms lexical_iff
#print axioms agrees
#print axioms exact_two
#print axioms exact_two_literal
#print axioms exact_two_iff
#print axioms satisfiable

end L4Factoidal.OWL.BooleanSemantics
