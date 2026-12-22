/-
A sufficient OWL 2 Direct Semantics entailment check, Tables 4, 5 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Propagate explicitly positive and negative named class memberships.
The checker retains a row for each subject of a class assertion or
an object property assertion. Each round reads the preceding rows, so permuting the
axioms cannot change which derivations fit within the search bound.
-/
import L4Factoidal.OWL.DirectMembership

namespace L4Factoidal.OWL.MembershipCheck
open L4Factoidal.RDF Struct

local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

private inductive Fact where
  | pos (c : WfIri)
  | neg (c : WfIri)
  deriving DecidableEq

private def Fact.expr : Fact → ClassExpr
  | .pos c => .cls c
  | .neg c => .complement (.cls c)

private def project : ClassExpr → Option Fact
  | .cls c => some (.pos c)
  | .complement (.cls c) => some (.neg c)
  | _ => none

private def known (fs : List Fact) (c : ClassExpr) : Bool :=
  (project c).any fun f => decide (f ∈ fs)

private abbrev Rows := List (Individual × List Fact)

private def lookup (r : Rows) (a : Individual) : List Fact :=
  r.flatMap fun (b,fs) => if b = a then fs else []

private def subject : Axiom → Option Individual
  | .classAssertion _ _ a | .objectPropertyAssertion _ _ a _ => some a
  | _ => none

private def names (xs : List Axiom) : List Individual := (xs.filterMap subject).eraseDups

private def table (xs : List Axiom) (f : Individual → List Fact) : Rows :=
  (names xs).map fun a => (a, (f a).eraseDups)

private theorem mem_table {xs : List Axiom} {f : Individual → List Fact} {a : Individual}
    {z : Fact} : z ∈ lookup (table xs f) a ↔ a ∈ names xs ∧ z ∈ f a := by
  simp only [lookup, table, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b,hb,rfl⟩, hit⟩
    by_cases eq : b = a
    · subst b
      exact ⟨hb, by simpa using hit⟩
    · simp [eq] at hit
  · rintro ⟨ha,hz⟩
    exact ⟨_, ⟨a,ha,rfl⟩, by simpa using hz⟩

private def unpack : ClassExpr → List ClassExpr
  | .intersection cs => cs
  | c => [c]

private def seed (a : Individual) : Axiom → List ClassExpr
  | .classAssertion _ c b => if a = b then unpack c else []
  | _ => []

private def edge (a : Individual) : Axiom → Option (ObjPropExpr × Individual)
  | .objectPropertyAssertion _ p b d => if a = b then some (p,d) else none
  | _ => none

private def via (es : List (ObjPropExpr × Individual)) (r : Rows) (p : ObjPropExpr)
    (c : ClassExpr) : Bool :=
  es.any fun (q,b) => decide (p = q) && known (lookup r b) c

private abbrev Here := ClassExpr → Bool
private abbrev Along := ObjPropExpr → ClassExpr → Bool

private def hit (h : Here) (e : Along) : ClassExpr → Bool
  | .intersection cs => cs.all h
  | .someValuesFrom p c => e p c
  | c => h c

/-- For a proposed missing conjunct ¬C, check every other conjunct.
An absent fact never counts as a proof of its complement. -/
private def other (h : Here) (c : WfIri) (b : ClassExpr) : Bool :=
  h b || match b with
    | .complement (.cls d) => d == c
    | _ => false

private def missing (h : Here) (cs : List ClassExpr) : ClassExpr → Option ClassExpr
  | .complement (.cls c) => if cs.all (other h c) then some (.cls c) else none
  | _ => none

private def exclude (h : Here) : ClassExpr → List ClassExpr
  | .intersection cs => cs.filterMap (missing h cs)
  | _ => []

private def grow (h : Here) (e : Along) : Axiom → List ClassExpr
  | .subClassOf _ c d =>
    if hit h e c then unpack d else if h (.complement d) then exclude h c else []
  | .equivalentClasses _ cs =>
    if cs.any (hit h e) then cs.flatMap unpack
    else if cs.any (fun d => h (.complement d)) then cs.flatMap (exclude h) else []
  | _ => []

private def advance (xs : List Axiom) (r : Rows) (a : Individual) : List Fact :=
  let here := lookup r a
  let next := via (xs.filterMap (edge a)) r
  here ++ (xs.flatMap (grow (known here) next)).filterMap project

private def rounds (xs : List Axiom) : Nat → Rows
  | 0 => table xs fun a => .pos DS.thing :: (xs.flatMap (seed a)).filterMap project
  | n+1 => table xs (advance xs (rounds xs n))

private def target : Axiom → Bool
  | .classAssertion _ (.cls c) _ => c != DS.thing
  | .classAssertion _ (.complement (.cls _)) _ => true
  | _ => false

private def goal (q : Individual → Here) : Axiom → Bool
  | .classAssertion _ c a => q a c
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

private def answers (r : Rows) (a : Individual) (c : ClassExpr) : Bool :=
  match c with
  | .cls d => d == DS.thing || known (lookup r a) c
  | _ => known (lookup r a) c

/-- Client resource bounds, independent of the Direct Semantics. -/
def maxRounds : Nat := 8
def maxIndividuals : Nat := 64

/-- Inputs present two resolved axiom closures. A negative result leaves
entailment open. Reject unsupported goals before constructing the table. -/
def check (xs ys : List Axiom) : Bool :=
  ys.any target && ys.all (goal fun _ c => (project c).isSome) &&
  decide ((names xs).length ≤ maxIndividuals) &&
  ys.all (goal (answers (rounds xs maxRounds)))

variable {xs : List Axiom} {a : Individual} {c : ClassExpr} {f : Fact}

private theorem expr_project (h : project c = some f) : f.expr = c := by
  unfold project at h
  split at h <;> cases h <;> rfl

private abbrev Member (xs : List Axiom) := DS.MemberOf (fun ax => ax ∈ xs)
private abbrev Valid (xs : List Axiom) (r : Rows) :=
  ∀ a, ∀ f ∈ lookup r a, Member xs a f.expr

private theorem known_sound {fs : List Fact}
    (valid : ∀ f ∈ fs, Member xs a f.expr) (h : known fs c = true) : Member xs a c := by
  unfold known at h
  cases eq : project c with
  | none => simp [eq] at h
  | some z =>
    rw [← expr_project eq]
    exact valid z (by simpa [eq] using h)

private theorem via_sound {r : Rows} (valid : Valid xs r) {p : ObjPropExpr}
    (ok : via (xs.filterMap (edge a)) r p c = true) :
    Member xs a (.someValuesFrom p c) := by
  obtain ⟨⟨q,b⟩,mem,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨ax,ha,read⟩ := List.mem_filterMap.mp mem
  obtain ⟨same,hb⟩ := Bool.and_eq_true_iff.mp hit
  cases of_decide_eq_true same
  unfold edge at read
  split at read
  · split at read
    · next eq =>
      subst a
      cases read
      exact .witness ha (known_sound (valid _) hb)
    · contradiction
  · contradiction

private theorem unpack_sound {d : ClassExpr} (mem : Member xs a c) (h : d ∈ unpack c) :
    Member xs a d := by
  unfold unpack at h
  split at h
  · exact .apply (.conjunct h) mem
  · cases List.mem_singleton.mp h
    exact mem

private theorem hit_sound {h : Here} {e : Along}
    (localOk : ∀ d, h d = true → Member xs a d)
    (edgeOk : ∀ p d, e p d = true → Member xs a (.someValuesFrom p d))
    (ok : hit h e c = true) : Member xs a c := by
  unfold hit at ok
  split at ok
  · exact .meet fun d hd => localOk d (List.all_eq_true.mp ok d hd)
  · exact edgeOk _ _ ok
  · exact localOk _ ok

private theorem exclude_sound {h : Here} {d t : ClassExpr}
    (localOk : ∀ b, h b = true → Member xs a b)
    (rule : DS.Implies (fun ax => ax ∈ xs) c d)
    (neg : h (.complement d) = true) (mem : t ∈ exclude h c) : Member xs a t := by
  unfold exclude at mem
  split at mem
  · obtain ⟨b,_,test⟩ := List.mem_filterMap.mp mem
    unfold missing at test
    split at test
    · split at test
      · next ok =>
        cases test
        apply DS.MemberOf.exclude rule (localOk _ neg)
        intro z hz ne
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok z hz) with yes | eq
        · exact localOk _ yes
        · split at eq
          · cases eq_of_beq eq
            exact (ne rfl).elim
          · contradiction
      · contradiction
    · contradiction
  · contradiction

private theorem grow_sound {h : Here} {e : Along}
    (localOk : ∀ d, h d = true → Member xs a d)
    (edgeOk : ∀ p d, e p d = true → Member xs a (.someValuesFrom p d))
    {ax : Axiom} (given : ax ∈ xs) (mem : c ∈ grow h e ax) : Member xs a c := by
  unfold grow at mem
  split at mem
  · split at mem
    · next ok => exact unpack_sound (.apply (.sub given) (hit_sound localOk edgeOk ok)) mem
    · split at mem
      · next neg => exact exclude_sound localOk (.sub given) neg mem
      · contradiction
  · split at mem
    · next ok =>
      obtain ⟨x,hx,yes⟩ := List.any_eq_true.mp ok
      obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp mem
      exact unpack_sound (.apply (.equivalent given hx hd) (hit_sound localOk edgeOk yes)) found
    · split at mem
      · next ok =>
        obtain ⟨d,hd,neg⟩ := List.any_eq_true.mp ok
        obtain ⟨x,hx,found⟩ := List.mem_flatMap.mp mem
        exact exclude_sound localOk (.equivalent given hx hd) neg found
      · contradiction
  · contradiction

private theorem rounds_sound (xs : List Axiom) (n : Nat) : Valid xs (rounds xs n) := by
  induction n with
  | zero =>
    intro i z hz
    obtain ⟨_,mem⟩ := mem_table.mp hz
    rcases List.mem_cons.mp mem with rfl | found
    · exact .top _
    obtain ⟨d,hd,proj⟩ := List.mem_filterMap.mp found
    rw [expr_project proj]
    obtain ⟨ax,ha,m⟩ := List.mem_flatMap.mp hd
    unfold seed at m
    split at m
    · split at m
      · next eq => subst i; exact unpack_sound (.given ha) m
      · contradiction
    · contradiction
  | succ n ih =>
    intro i z hz
    obtain ⟨_,mem⟩ := mem_table.mp hz
    rcases List.mem_append.mp mem with old | found
    · exact ih _ _ old
    obtain ⟨d,hd,proj⟩ := List.mem_filterMap.mp found
    rw [expr_project proj]
    obtain ⟨ax,ha,m⟩ := List.mem_flatMap.mp hd
    exact grow_sound (fun _ => known_sound (ih i)) (fun _ _ => via_sound ih) ha m

private theorem answer_sound {r : Rows} (valid : Valid xs r) (h : answers r a c = true) :
    Member xs a c := by
  unfold answers at h
  split at h
  · rcases Bool.or_eq_true_iff.mp h with top | mem
    · cases eq_of_beq top
      exact .top _
    · exact known_sound (valid a) mem
  · exact known_sound (valid a) h

theorem sound {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun ax => ax ∈ xs) (fun ax => ax ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro o d I sat
  apply I.satisfies_model
  intro ax ha
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 ax ha
  unfold goal at ok
  split at ok
  · exact (answer_sound (rounds_sound xs _) ok).holds sat
  all_goals first | exact True.intro | contradiction

#print axioms sound

private theorem unique (bs : List Individual) : bs.eraseDups.Nodup := by
  match bs with
  | [] => simp
  | b :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique (rest.filter fun z => !z == b)⟩
termination_by bs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem names_perm {xs ys : List Axiom} (same : ∀ ax, ax ∈ xs ↔ ax ∈ ys) :
    (names xs).Perm (names ys) := by
  apply (List.perm_ext_iff_of_nodup (unique _) (unique _)).mpr
  intro i
  simp only [List.mem_eraseDups, List.mem_filterMap, same]

private abbrev Agree (r s : Rows) :=
  ∀ i z, z ∈ lookup r i ↔ z ∈ lookup s i

private theorem known_congr {r s : Rows} (eq : Agree r s) (i : Individual) :
    known (lookup r i) = known (lookup s i) := by
  funext b
  unfold known
  cases project b with
  | none => rfl
  | some f => simp [eq i f]

private theorem rounds_congr {xs ys : List Axiom} (same : ∀ ax, ax ∈ xs ↔ ax ∈ ys) (n : Nat) :
    Agree (rounds xs n) (rounds ys n) := by
  have persons (i : Individual) : i ∈ names xs ↔ i ∈ names ys := (names_perm same).mem_iff
  induction n with
  | zero =>
    intro i z
    simp only [rounds, mem_table, persons, List.mem_cons, List.mem_filterMap,
      List.mem_flatMap, same]
  | succ n ih =>
    intro i z
    have edges : via (xs.filterMap (edge i)) (rounds xs n) =
        via (ys.filterMap (edge i)) (rounds ys n) := by
      funext p d
      rw [Bool.eq_iff_iff]
      simp only [via, List.any_eq_true, List.mem_filterMap, same, known_congr ih]
    simp only [rounds, mem_table, advance, persons, List.mem_append, List.mem_filterMap,
      List.mem_flatMap, same, known_congr ih, edges, ih]

/-- The bounds and the answers depend only on the two sets of axioms. -/
theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ ax, ax ∈ xs ↔ ax ∈ xs') (right : ∀ ax, ax ∈ ys ↔ ax ∈ ys') :
    check xs ys = check xs' ys' := by
  have reply : answers (rounds xs maxRounds) = answers (rounds xs' maxRounds) := by
    funext i d
    unfold answers
    simp only [known_congr (rounds_congr left maxRounds)]
  rw [Bool.eq_iff_iff]
  simp only [check, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, right,
    (names_perm left).length_eq, reply]

#print axioms check_congr

end L4Factoidal.OWL.MembershipCheck
