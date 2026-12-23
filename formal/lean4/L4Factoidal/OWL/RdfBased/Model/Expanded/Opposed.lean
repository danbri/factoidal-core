/-
A witness for OWL 2 RDF-Based Semantics (2012), §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Two distinct restriction classes both refer to the empty property.
The universal class admits every upper bound and the empty class
admits every positive lower bound. Preserve all old class comparisons
while removing inverse functionality of the restriction link. The
restriction predicates now share some pairs with existing relations,
so the property disjointness table must change as well.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedClasses
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF RL

structure Numbers (M : Family) where
  zero : M.A
  zero_mem : M.space xsdNonNegativeInteger zero
  pos : ∃ a b, M.space xsdNonNegativeInteger a ∧ M.space xsdNonNegativeInteger b ∧
      a ≠ zero ∧ b ≠ zero ∧ a ≠ b

variable {M : Family} (n : Numbers M)

def bit (i j : Nat) : Nat := 1 <<< (i * width + j)

def domainMask := (lo 1 ^^^ bit 17 33) ||| bit 17 25

def rangeMask :=
  (lo 2 ^^^ (bit 15 38 ||| bit 63 26 ||| bit 63 34 ||| bit 63 35 ||| bit 63 36 ||| bit 63 40)) |||
    bit 15 31 ||| bit 15 32 ||| bit 15 34 ||| bit 15 35 ||| bit 15 37 ||| bit 15 39 |||
    bit 17 41 ||| bit 17 44 ||| bit 64 41 ||| bit 64 44 ||| bit 62 25 ||| bit 63 25

def disjointMask :=
  lo 7 ^^^ (bit 0 63 ||| bit 4 63 ||| bit 8 63 ||| bit 10 63 ||| bit 10 62 |||
     bit 63 0 ||| bit 63 4 ||| bit 63 8 ||| bit 63 10 ||| bit 62 10)

def linkMask := bit 29 24 ||| bit 30 24
def allMask := bit 29 30 ||| bit 25 25 ||| bit 25 26 ||| bit 26 27
def someMask := bit 30 29 ||| bit 26 31

def allowed (positive : Bool) (a : M.A) :=
  M.space xsdNonNegativeInteger a ∧ (positive = true → a ≠ n.zero)

def source (positive : Bool) : Kind := if positive then 5 else 4

def boundEdge (positive : Bool) (x y : U M) :=
  x = cls (source positive) ∧ ∃ a, y = .value a ∧ allowed n positive a

def rangeEdge (x y : U M) :=
  Rel rangeMask (tag x) (tag y) ∧
  ∀ positive : Bool, x = prop (if positive then 17 else 34) →
    ∀ t, y = .dt t → ∀ a, allowed n positive a → M.space t a

def replaceRow (p : Point) (x y : U M) (otherwise : Prop) : Prop :=
  if p = pp 0 then classify x y else
  if p = pp 1 then Rel domainMask (tag x) (tag y) else
  if p = pp 2 then rangeEdge n x y else
  if p = pp 7 then Rel disjointMask (tag x) (tag y) else
  if p = pp 15 then Rel linkMask (tag x) (tag y) else
  if p = pp 17 then boundEdge n true x y else
  if p = pp 32 then Rel allMask (tag x) (tag y) else
  if p = pp 33 then Rel someMask (tag x) (tag y) else
  if p = pp 34 then boundEdge n false x y else otherwise

/-- Negative assertions include assertions about either target property.
Recursion uses only the source subterm of the assertion resource. -/
def target (data : Bool) (x y : U M) : Prop :=
  match x with
  | .neg a q b v => v = data ∧ y = b ∧
      (data = true → member 6 (property (M := M) q) ∧ member 2 b) ∧ ¬
        (if index q = 21 then target false a b else
         if index q = 22 then target true a b else
         replaceRow n (pp (index q)) a b (rel q a b))
  | _ => Rel (lo (if data then 22 else 21)) (tag x) (tag y)
termination_by structural x

def extension (r x y : U M) : Prop :=
  if tag r = pp 21 then target n false x y else
  if tag r = pp 22 then target n true x y else
  replaceRow n (tag r) x y (relation r x y)

def safe (i : Point) : Prop :=
  i ≠ pp 7 ∧ i ≠ pp 15 ∧ i ≠ pp 17 ∧ i ≠ pp 21 ∧ i ≠ pp 22 ∧
    i ≠ pp 32 ∧ i ≠ pp 33 ∧ i ≠ pp 34

instance (i : Point) : Decidable (safe i) := by unfold safe; infer_instance

/-- Witness invariant.
Says: each resource with an outgoing property extension is a property.
Does not say: every property has a nonempty extension. -/
theorem typed {r x y : U M} (h : extension n r x y) : IP r := by
  have yes (p : Pred) (e : tag r = pp p) : IP r := (old_ip _).mpr ⟨p,e⟩
  unfold extension replaceRow at h
  repeat' first | split at h | exact yes _ ‹_› | exact edge_ip (fun _ => nil) h

/-- Preservation of the RDF and RDFS rows.
Says: outside the modified subjects and predicates, old pairs remain.
Does not say: all old pairs survive in the larger interpretation. -/
theorem keep_row {s p y : U M} (hs : safe (tag s)) (hp : safe (tag p))
    (h : relation p s y) : extension n p s y := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := hp
  rw [extension,if_neg d,if_neg e,replaceRow]
  split
  · rename_i hit
    have eq : p = prop 0 := pin hit (hit.symm ▸ (by decide : dup (pp 0) = false))
    rw [eq] at h
    exact (preserved hs.2.1).mpr ((icext_iff (fun _ => nil) _ _).mp h)
  split
  · rename_i hit
    have eq : p = prop 1 := pin hit (hit.symm ▸ (by decide : dup (pp 1) = false))
    rw [eq] at h
    have cert : ∀ i : Point, safe i → ∀ j : Point, Rel (lo 1) i j → Rel domainMask i j := by
      unfold Rel
      decide +kernel
    exact cert _ hs _ ((ordinary (p := 1) (by decide) _ _).mp
      ((prop_edge (fun _ => nil) 1 _ _).mp h))
  split
  · rename_i hit
    have eq : p = prop 2 := pin hit (hit.symm ▸ (by decide : dup (pp 2) = false))
    rw [eq] at h
    have cert : ∀ i : Point, safe i → ∀ j : Point, Rel (lo 2) i j → Rel rangeMask i j := by
      unfold Rel
      decide +kernel
    refine ⟨cert _ hs _ ((ordinary (p := 2) (by decide) _ _).mp
      ((prop_edge (fun _ => nil) 2 _ _).mp h)),?_⟩
    rintro (_|_) rfl
    · exact (hs.2.2.2.2.2.2.2 rfl).elim
    · exact (hs.2.2.1 rfl).elim
  exact h

#print axioms typed
#print axioms keep_row
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
