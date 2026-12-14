/-
Sufficient data-property clashes under OWL 2 Direct Semantics, Tables 4,
7 and 10. https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Use one scope for anonymous individuals. Structural equality of literals
suffices for equal denotations. Unequal spellings give no evidence of
unequal values, and a negative result is inconclusive.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DataClashes
open L4Factoidal.RDF Struct

private def name : Individual → WfIri ⊕ String
  | .named i => .inl i
  | .anon s => .inr s

private structure Fact where
  p : WfIri
  a : Individual
  l : WfLiteral

private def fact : Axiom → Option Fact
  | .dataPropertyAssertion _ p a l
  | .classAssertion _ (.dataHasValue p l) a => some ⟨p, a, l⟩
  | _ => none

private def present (fs : List Fact) (p : WfIri) (a : Individual) (l : WfLiteral) : Bool :=
  fs.any fun f => decide (f.p = p ∧ name f.a = name a ∧
    Structural.literalId f.l = Structural.literalId l)

private def clash (fs : List Fact) : Axiom → Bool
  | .classAssertion _ (.dataSomeValuesFrom [p] _) _
  | .classAssertion _ (.dataHasValue p _) _
  | .dataPropertyAssertion _ p _ _ => decide (p = DS.bottomData)
  | .negativeDataPropertyAssertion _ p a l => present fs p a l
  | .disjointDataProperties _ ps =>
    fs.any fun f => decide (f.p ∈ ps) &&
      ps.any fun q => decide (f.p ≠ q) && present fs q f.a f.l
  | _ => false

def check (xs : List Axiom) : Bool :=
  let fs := xs.filterMap fact
  xs.any (clash fs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
variable (I : DS.Interpretation v Obj Data)

private def trueFact (f : Fact) : Prop :=
  I.dp f.p (I.individual f.a) (I.literal f.l)

private theorem facts {xs : List Axiom} (sat : I.Satisfies (fun a => a ∈ xs)) :
    ∀ f ∈ xs.filterMap fact, trueFact I f := by
  intro f hf
  obtain ⟨a, ha, found⟩ := List.mem_filterMap.mp hf
  have ok := sat _ ha
  unfold fact at found
  split at found
  · cases found
    exact ok
  · cases found
    rw [DS.Interpretation.holds, DS.Interpretation.expr] at ok
    exact ok
  · contradiction

private theorem name_inj {a b : Individual} (h : name a = name b) : a = b := by
  cases a <;> cases b <;> simp_all [name]

private theorem present_sound {fs : List Fact} (ok : ∀ f ∈ fs, trueFact I f)
    {p : WfIri} {a : Individual} {l : WfLiteral} (h : present fs p a l = true) :
    I.dp p (I.individual a) (I.literal l) := by
  obtain ⟨f, hf, eq⟩ := List.any_eq_true.mp h
  obtain ⟨rfl, hn, hl⟩ := of_decide_eq_true eq
  rw [← name_inj hn, ← I.literal_congr (congrArg Prod.fst hl)]
  exact ok f hf

private theorem impossible {fs : List Fact} (ok : ∀ f ∈ fs, trueFact I f)
    {a : Axiom} (ha : I.holds a) (h : clash fs a = true) : False := by
  unfold clash at h
  split at h
  · obtain rfl := of_decide_eq_true h
    rw [DS.Interpretation.holds, DS.Interpretation.expr] at ha
    obtain ⟨p, hp, y, pos, _⟩ := ha
    cases hp
    exact I.bottomData _ _ pos
  · obtain rfl := of_decide_eq_true h
    rw [DS.Interpretation.holds, DS.Interpretation.expr] at ha
    exact I.bottomData _ _ ha
  · obtain rfl := of_decide_eq_true h
    exact I.bottomData _ _ ha
  · exact ha (present_sound I ok h)
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨f, hf, hp, q, hq, ne, pos⟩ := h
    exact ha f.p hp q hq ne _ _ ⟨ok f hf, present_sound I ok pos⟩
  · contradiction

theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨_, _, J, sat⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  obtain ⟨a, ha, bad⟩ := List.any_eq_true.mp h
  exact impossible J (facts J sat) (sat a ha) bad

theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  have mapped (f : Fact) :
      f ∈ xs.filterMap fact ↔ f ∈ ys.filterMap fact := by
    simp only [List.mem_filterMap, same]
  have each (a : Axiom) :
      clash (xs.filterMap fact) a = true ↔ clash (ys.filterMap fact) a = true := by
    unfold clash
    split <;> simp only [present, List.any_eq_true, Bool.and_eq_true, mapped]
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.any_eq_true, same, each]

section
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : Individual := .named ⟨"urn:i", rfl⟩
private def b : Individual := .anon "urn:i"
private def int (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def pos : Axiom := .dataPropertyAssertion [] p a (int "1")
private def disj : Axiom := .disjointDataProperties [] [q, p]
private def tagged : WfLiteral := ⟨⟨"book", rdfLangString, some "en", none⟩, rfl⟩
private def plain : WfLiteral := ⟨⟨"book@en", DS.rdfPlainLiteral, none, none⟩, rfl⟩

#guard check [.classAssertion [] (.dataSomeValuesFrom [DS.bottomData] (.datatype xsdInteger)) a]
#guard check [.classAssertion [] (.dataHasValue DS.bottomData (int "1")) b]
#guard check [.dataPropertyAssertion [] DS.bottomData a (int "1")]
#guard !check [.classAssertion [] (.dataSomeValuesFrom [p] (.datatype xsdInteger)) a]
#guard check [.negativeDataPropertyAssertion [] p a (int "1"), pos]
#guard check [.classAssertion [] (.dataHasValue p tagged) b,
  .negativeDataPropertyAssertion [] p b plain]
#guard !check [pos, .negativeDataPropertyAssertion [] p b (int "1")]
#guard !check [pos, .negativeDataPropertyAssertion [] q a (int "1")]
#guard check [pos, disj, .dataPropertyAssertion [] q a (int "1")]
#guard !check [disj, pos, pos]
#guard !check [disj, pos, .dataPropertyAssertion [] q b (int "1")]
#guard !check [disj, pos, .dataPropertyAssertion [] q a (int "2")]
-- No datatype reasoning, even for alternate spellings of the same integer.
#guard !check [pos, .negativeDataPropertyAssertion [] p a (int "+1")]
#guard !check [pos, .functionalDataProperty [] p, .dataPropertyAssertion [] p a (int "+1")]
end

#print axioms sound
#print axioms check_congr

end L4Factoidal.OWL.DataClashes
