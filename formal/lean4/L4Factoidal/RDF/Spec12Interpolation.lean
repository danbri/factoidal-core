/-
RDF 1.2 Semantics §5.3, interpolation lemma and Appendix B.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

Arbitrary graph sets. The proof needs neither a groundness hypothesis
nor a depth bound. Partial literal denotation and the sorts of predicate
and resource positions matter when composing a substitution.
-/
import L4Factoidal.RDF.Spec12Facts
import L4Factoidal.RDF.Instance

namespace L4Factoidal.RDF.Spec12

section Soundness
variable {i : Model} {a a' : Assignment i} {m : BnodeSubst}

/-- Where a substituted term denotes a resource, use that very resource.
Elsewhere a dummy value suffices. Such a term cannot have occupied a
subject or object position of a true triple, even inside a triple term. -/
private def Tracks (i : Model) (a : Assignment i) (m : BnodeSubst) (a' : Assignment i) : Prop :=
  ∀ b v, value i a (m b) = some v → i.IR v → (a' b).val = v

private theorem tracking (i : Model) (a : Assignment i) (m : BnodeSubst) :
    ∃ a', Tracks i a m a' := by
  classical
  let pick (b : BNodeId) : {x // i.IR x} :=
    if h : ∃ v, value i a (m b) = some v ∧ i.IR v then
      ⟨h.choose, h.choose_spec.2⟩
    else ⟨i.witness, i.inhabited⟩
  refine ⟨pick, ?_⟩
  intro b v hv hr
  have h : ∃ v, value i a (m b) = some v ∧ i.IR v := ⟨v, hv, hr⟩
  simp only [pick, dif_pos h]
  exact Option.some.inj (h.choose_spec.1.symm.trans hv)

private theorem subst_subject (rel : Tracks i a m a') {pat s : Subject}
    (inst : SubjInst m pat s) (hr : i.IR (subject i a s)) :
    subject i a' pat = subject i a s := by
  cases pat with
  | iri k => cases (show s = .iri k from inst); rfl
  | bnode b =>
    apply rel b _ _ hr
    rw [show m b = subjTerm s from inst]
    cases s <;> rfl

private theorem subst_value (rel : Tracks i a m a') :
    ∀ {pat o : Term} {v : i.Carrier}, TermInst m pat o →
      value i a o = some v → i.IR v → value i a' pat = some v
  | .iri k, o, _, h, hv, _ => by cases (show o = .iri k from h); exact hv
  | .literal l, o, _, h, hv, _ => by cases (show o = .literal l from h); exact hv
  | .bnode b, _, v, h, hv, hr =>
    congrArg some (rel b v (by rw [show m b = _ from h]; exact hv) hr)
  | .tripleTerm ps p po, _, _, inst, hv, _ => by
    obtain ⟨s, o, rfl, hs, ho⟩ := inst
    rw [value, Option.bind_eq_some_iff] at hv
    obtain ⟨y, hy, hit⟩ := hv
    obtain ⟨rs, _, ro⟩ := (i.domain _ _ _).mp ⟨_, hit⟩
    rw [value, subst_subject rel hs rs, subst_value rel ho hy ro]
    exact hit

theorem interpolationSound {g h : GraphDen} (inst : g.SimpleEntailmentSpec h) : Entails g h := by
  obtain ⟨m, hm⟩ := inst
  rintro i ⟨a, ha⟩
  obtain ⟨a', rel⟩ := tracking i a m
  refine ⟨a', fun t ht => ?_⟩
  obtain ⟨u, hu, hp, hs, ho⟩ := hm t ht
  obtain ⟨y, hy, ext⟩ := ha u hu
  obtain ⟨rs, _, ro⟩ := i.extension ext
  refine ⟨y, subst_value rel ho hy ro, ?_⟩
  rw [hp, subst_subject rel hs rs]
  exact ext

end Soundness

/-! ## A separating interpretation

The domain must contain IT(x,p,y) for *all* admissible arguments.
Ordinary RDF syntax alone would fail here. For example the subject
of an RDF triple cannot be a literal. Use unrestricted trees in the
domain and reflect only the trees that actually occur in graph rows. -/
namespace Free

inductive Node where
  | iri (k : WfIri)
  | bnode (b : BNodeId)
  | literal (l : WfLiteral)
  | triple (s p o : Node)

def codeS : Subject → Node
  | .iri k => .iri k
  | .bnode b => .bnode b

def code : Term → Node
  | .iri k => .iri k
  | .bnode b => .bnode b
  | .literal l => .literal l
  | .tripleTerm s p o => .triple (codeS s) (.iri p) (code o)

/-- Only the left inverse on codes is used. Irrelevant trees map to
a fixed term so the instance substitution is total. -/
def decode : Node → Term
  | .iri k => .iri k
  | .bnode b => .bnode b
  | .literal l => .literal l
  | .triple (.iri k) (.iri p) o => .tripleTerm (.iri k) p (decode o)
  | .triple (.bnode b) (.iri p) o => .tripleTerm (.bnode b) p (decode o)
  | .triple .. => .bnode ""

theorem decode_code : ∀ t, decode (code t) = t
  | .iri _ | .bnode _ | .literal _ => rfl
  | .tripleTerm s _ o => by cases s <;> simp [code, codeS, decode, decode_code o]

def model (g : GraphDen) : Model where
  Carrier := Node
  IR := fun _ => True
  IP := fun _ => True
  witness := .bnode ""
  inhabited := trivial
  IS := .iri
  name _ := .inl trivial
  IL l := some (.literal l)
  literal _ := trivial
  IEXT p x y := ∃ t ∈ g, p = Node.iri t.p ∧ x = codeS t.s ∧ y = code t.o
  extension _ := ⟨trivial, trivial, trivial⟩
  IT s p o := some (.triple s p o)
  domain _ _ _ := by simp
  proposition _ := trivial
  injective {s p o s' p' o' v} h h' := Node.triple.inj (Option.some.inj (h.trans h'.symm))

def identity (g : GraphDen) : Assignment (model g) := fun b => ⟨Node.bnode b, trivial⟩

theorem subject_id (g : GraphDen) (s : Subject) :
    subject (model g) (identity g) s = codeS s := by cases s <;> rfl

theorem value_id (g : GraphDen) : ∀ t, value (model g) (identity g) t = some (code t)
  | .iri _ | .bnode _ | .literal _ => rfl
  | .tripleTerm s _ o => by rw [value, subject_id, value_id g o]; rfl

theorem satisfies (g : GraphDen) : Satisfies (model g) g := by
  refine ⟨identity g, fun t ht => ⟨code t.o, value_id g t.o, ?_⟩⟩
  exact ⟨t, ht, rfl, subject_id g t.s, rfl⟩

variable {g : GraphDen}

def subst (a : Assignment (model g)) : BnodeSubst := fun b => decode (a b).val

theorem reflectSubject (a : Assignment (model g)) {s u : Subject}
    (h : subject (model g) a s = codeS u) : SubjInst (subst a) s u := by
  cases s with
  | iri k =>
    change Node.iri k = codeS u at h
    cases u <;> simp_all [codeS, SubjInst]
  | bnode b =>
    change (a b).val = codeS u at h
    rw [SubjInst, subst, h]
    cases u <;> rfl

theorem reflectTerm (a : Assignment (model g)) :
    ∀ {t u : Term}, value (model g) a t = some (code u) → TermInst (subst a) t u
  | .iri k, u, h => by
    rw [TermInst, ← decode_code u, ← Option.some.inj h]
    rfl
  | .literal l, u, h => by
    rw [TermInst, ← decode_code u, ← Option.some.inj h]
    rfl
  | .bnode b, u, h => by
    rw [TermInst, subst, Option.some.inj h, decode_code]
  | .tripleTerm s p o, u, h => by
    obtain ⟨y, hy, hit⟩ := (denotes_iff (model g) a ⟨s, p, o⟩ (code u)).mp h
    change some (Node.triple (subject (model g) a s) (.iri p) y) = some (code u) at hit
    cases u with
    | tripleTerm us up uo =>
      obtain ⟨hs, hp, rfl⟩ := Node.triple.inj (Option.some.inj hit)
      cases Node.iri.inj hp
      exact ⟨us, uo, rfl, reflectSubject a hs, reflectTerm a hy⟩
    | _ => simp [code] at hit

end Free

theorem interpolationComplete {g h : GraphDen} (ent : Entails g h) :
    g.SimpleEntailmentSpec h := by
  obtain ⟨a, ha⟩ := ent (Free.model g) (Free.satisfies g)
  refine ⟨Free.subst a, fun t ht => ?_⟩
  obtain ⟨y, hv, u, hu, hp, hs, rfl⟩ := ha t ht
  exact ⟨u, hu, Free.Node.iri.inj hp, Free.reflectSubject a hs, Free.reflectTerm a hv⟩

theorem interpolation {g h : GraphDen} : Entails g h ↔ g.SimpleEntailmentSpec h :=
  ⟨interpolationComplete, interpolationSound⟩

#print axioms Free.satisfies
#print axioms interpolation

end L4Factoidal.RDF.Spec12
