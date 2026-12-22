/-
Finite search for instances of proved laws. Match the head against the
goal and then the body against the premise. Repeated variables denote
one term. Different variables are allowed to coincide. No constraint
is imposed on the number of antecedents or length of the input.
-/
import L4Factoidal.OWL.RdfBased.ResourceLaw
import L4Factoidal.OWL.RdfBased.LegacyScope
import L4Factoidal.OWL.RdfBased.ResourceOrder

namespace L4Factoidal.OWL.RdfBased.ResourceLaw
open L4Factoidal.RDF SharedRestrictionCheck

abbrev Bindings := Nat → Option Term

def bindTerm (σ : Bindings) (pattern : Symbol) (t : Term) : Option Bindings :=
  match pattern with
  | .iri u => if t = .iri u then some σ else none
  | .var n =>
    match σ n with
    | none => some (fun j => if j = n then some t else σ j)
    | some s => if t = s then some σ else none

def bindTriple (σ : Bindings) (u : Atom) (t : Triple) : Option Bindings :=
  (bindTerm σ u.p (.iri t.p)).bind fun σ =>
    (bindTerm σ u.s (subjTerm t.s)).bind fun σ => bindTerm σ u.o t.o

def findBody (xs : List Triple) : List Atom → Bindings → Bool
  | [], _ => true
  | u :: us, σ => xs.any fun t =>
    match bindTriple σ u t with
    | none => false
    | some τ => findBody xs us τ

def applies (xs : List Triple) (goal : Triple) (law : Law) : Bool :=
  match bindTriple (fun _ => none) law.head goal with
  | none => false
  | some σ => findBody xs law.body σ

/-- Each required triple is either given or justified by one law.
The vocabulary check applies to every conclusion, including laws
with no antecedents. -/
def check (laws : List Law) (xs ys : List Triple) : Bool :=
  resourceOnly xs && resourceOnly ys && ys.all (fun t =>
    Legacy.inScope xs t && (decide (t ∈ xs) || laws.any (applies xs t)))

variable {i : RDF.Interp} {p : Parameters i} {α : BnodeAssignment i.idom}
  {xs ys : List Triple} {σ τ : Bindings} {t : Triple} {u : Atom} {ρ : Nat → i.idom}

/-- A valuation can extend a partial substitution by arbitrary resources.
This relation is used backwards from the final successful search. -/
def Realises (i : RDF.Interp) (α : BnodeAssignment i.idom)
    (σ : Bindings) (ρ : Nat → i.idom) : Prop :=
  ∀ j t, σ j = some t → ρ j = denotTerm i α t

private theorem term_sound {s : Symbol} {v : Term}
    (ok : bindTerm σ s v = some τ) (h : Realises i α τ ρ) :
    Realises i α σ ρ ∧ s.value i ρ = denotTerm i α v := by
  cases s with
  | iri u =>
    simp only [bindTerm] at ok
    split at ok
    · rename_i eq
      cases Option.some.inj ok
      exact ⟨h,by rw [eq]; rfl⟩
    · contradiction
  | var n =>
    simp only [bindTerm] at ok
    split at ok
    · rename_i empty
      cases Option.some.inj ok
      refine ⟨?_,h n v (by simp)⟩
      intro j w hit
      by_cases eq : j = n
      · rw [eq,empty] at hit
        contradiction
      · exact h j w (by simp [eq,hit])
    · rename_i w hit
      split at ok
      · rename_i eq
        cases Option.some.inj ok
        exact ⟨h,h n v (by rw [eq]; exact hit)⟩
      · contradiction

private theorem triple_sound (ok : bindTriple σ u t = some τ)
    (h : Realises i α τ ρ) :
    Realises i α σ ρ ∧ (u.Holds i ρ ↔ TripleHolds i α t) := by
  simp only [bindTriple,Option.bind_eq_some_iff] at ok
  obtain ⟨_,hp,_,hs,ho⟩ := ok
  obtain ⟨h₁,obj⟩ := term_sound ho h
  obtain ⟨h₂,sub⟩ := term_sound hs h₁
  obtain ⟨h₃,pred⟩ := term_sound hp h₂
  exact ⟨h₃,by simp only [Atom.Holds,TripleHolds,pred,sub,obj,denot_subjTerm,denotTerm]⟩

theorem body_sound (holds : GraphDen.HoldsAll i α (.ofList xs))
    (body : List Atom) (ok : findBody xs body σ = true) :
    ∃ ρ, Realises i α σ ρ ∧ ∀ P, Implies i ρ P body → P := by
  induction body generalizing σ with
  | nil =>
    refine ⟨fun j => ((σ j).map (denotTerm i α)).getD i.idomWit,?_,fun _ h => h⟩
    intro j v hv
    simp [hv]
  | cons u us ih =>
    obtain ⟨t,ht,matchOk⟩ := List.any_eq_true.mp ok
    split at matchOk
    · contradiction
    · rename_i τ bound
      obtain ⟨ρ,real,applyBody⟩ := ih matchOk
      obtain ⟨real',eq⟩ := triple_sound bound real
      exact ⟨ρ,real',fun P impl => applyBody P (impl (eq.mpr (holds t ht)))⟩

theorem applies_sound (tables : SemanticTables i p)
    (holds : GraphDen.HoldsAll i α (.ofList xs))
    {law : Law} (ok : applies xs t law = true) : TripleHolds i α t := by
  unfold applies at ok
  split at ok
  · contradiction
  · rename_i σ bound
    obtain ⟨ρ,real,applyBody⟩ := body_sound holds _ ok
    exact (triple_sound bound real).2.mp (applyBody _ (law.sound tables ρ))

theorem body_congr {xs' : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ xs')
    (body : List Atom) : findBody xs body = findBody xs' body := by
  induction body with
  | nil => rfl
  | cons u us ih =>
    funext σ
    apply Bool.eq_iff_iff.mpr
    simp only [findBody,List.any_eq_true,same,ih]

theorem check_congr {xs' ys' : List Triple} (laws : List Law)
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check laws xs ys = check laws xs' ys' := by
  have eq : applies xs = applies xs' := by
    funext t law
    unfold applies
    rw [body_congr source]
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq,
    source,goal,eq,Legacy.scope_congr source,Legacy.resource_congr source,
    Legacy.resource_congr goal]

theorem proves {laws : List Law} (tables : SemanticTables i p)
    (holds : GraphDen.HoldsAll i α (.ofList xs))
    (ok : check laws xs ys = true) : GraphDen.HoldsAll i α (.ofList ys) := by
  intro t ht
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t ht
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2 with mem | found
  · have h : t ∈ xs := of_decide_eq_true mem
    exact holds t h
  · obtain ⟨law,_,valid⟩ := List.any_eq_true.mp found
    exact applies_sound tables holds valid

/-- Use one blank-node assignment throughout the proof. Syntactic
matching is sufficient, and need not find every possible valuation. -/
theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {laws : List Law} (ok : check laws xs ys = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  rintro v i l p e sem sat _ rfl
  have rdf := sem.rdf.toRdfs
  obtain ⟨cover,model⟩ := (rdf.toRdf.satisfies_project (compatible_resource hx l)).mp (sat _ rfl)
  apply (rdf.toRdf.satisfies_project (compatible_resource hy l)).mpr
  refine ⟨Legacy.covered cover rdf sem.names ?_,?_⟩
  · intro t ht
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t ht)).1
  · rw [project_resource] at model ⊢
    obtain ⟨α,holds⟩ := model
    exact ⟨α,proves sem.tables holds ok⟩

#print axioms applies_sound
#print axioms check_congr
#print axioms proves
#print axioms entails
end L4Factoidal.OWL.RdfBased.ResourceLaw
