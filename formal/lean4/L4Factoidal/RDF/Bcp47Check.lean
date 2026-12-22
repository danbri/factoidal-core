/-
A deterministic reader for the BCP 47 langtag production.
The order lemmas justify the greedy split at every optional or
repeated component. The final theorem refers to the independent
grammar and quantifies over all strings.
-/
import L4Factoidal.RDF.Bcp47Suffix
import L4Factoidal.RDF.Bcp47Order
import L4Factoidal.RDF.Bcp47Spelling

namespace L4Factoidal.RDF.Bcp47.Check

private def run (P : Subtag → Prop) [DecidablePred P] (ws : Words) : Words × Words :=
  (ws.takeWhile fun w => decide (P w), ws.dropWhile fun w => decide (P w))

private def optional (P : Subtag → Prop) [DecidablePred P] : Words → Option Subtag × Words
  | [] => (none, [])
  | w :: ws => if P w then (some w,ws) else (none,w :: ws)

private theorem run_ok (P : Subtag → Prop) [DecidablePred P] (ws : Words) :
    ws = (run P ws).1 ++ (run P ws).2 ∧ ∀ w ∈ (run P ws).1, P w :=
  ⟨List.takeWhile_append_dropWhile.symm, fun w h =>
    of_decide_eq_true (List.all_eq_true.mp List.all_takeWhile w h)⟩

private theorem optional_ok (P : Subtag → Prop) [DecidablePred P] (ws : Words) :
    ws = (optional P ws).1.toList ++ (optional P ws).2 ∧ ∀ w ∈ (optional P ws).1, P w := by
  cases ws with
  | nil => simp [optional]
  | cons w ws => by_cases h : P w <;> simp [optional,h]

private theorem run_exact (P : Subtag → Prop) [DecidablePred P] (xs ys : Words)
    (good : ∀ w ∈ xs, P w) (stop : ∀ w ws, ys = w :: ws → ¬ P w) :
    run P (xs ++ ys) = (xs,ys) := by
  have ok : ∀ w ∈ xs, decide (P w) = true := fun w h => decide_eq_true (good w h)
  unfold run
  rw [List.takeWhile_append_of_pos ok,List.dropWhile_append_of_pos ok]
  cases ys with
  | nil => simp
  | cons w ws => simp [stop w ws rfl]

private theorem optional_exact (P : Subtag → Prop) [DecidablePred P] (x : Option Subtag)
    (ys : Words) (good : ∀ w ∈ x, P w) (stop : ∀ w ws, ys = w :: ws → ¬ P w) :
    optional P (x.toList ++ ys) = (x,ys) := by
  cases x with
  | some w => simp [optional,good w rfl]
  | none =>
    cases ys with
    | nil => rfl
    | cons w ws => simp [optional,stop w ws rfl]

/-- Only a primary language of two or three letters can take extlangs.
The `language` check enforces the lower bound and the cap on the run. -/
private def extra (l : Subtag) (ws : Words) : Words × Words :=
  if l.length ≤ 3 then run (token alpha 3 3) ws else ([],ws)

private theorem extra_ok (l : Subtag) (ws : Words) :
    ws = (extra l ws).1 ++ (extra l ws).2 := by
  unfold extra
  split
  · exact (run_ok _ _).1
  · rfl

private theorem extra_exact (l : Subtag) (t : Tail) (h : language .rfc5646 l t.extlang)
    (ht : t.allowed) : extra l t.words = (t.extlang,
      t.script.toList ++ t.area.toList ++ t.variants ++ t.extensions.flatten ++ t.privatePart) := by
  unfold extra Tail.words
  rcases h with ⟨short,ext⟩ | ⟨long,none⟩
  · rw [if_pos short.2.1]
    simpa only [List.append_assoc] using
      run_exact _ t.extlang _ ext.2 (extlang_stop t ht)
  · have big : 4 ≤ l.length := long.elim (·.1) (fun a => Nat.le_trans (by decide) a.1)
    rw [if_neg (by omega),none,List.nil_append]

private instance (l : Subtag) (xs : Words) : Decidable (language .rfc5646 l xs) := by
  unfold language extended
  dsimp
  infer_instance

def normalTag : Words → Bool
  | [] => false
  | l :: ws =>
    let (ext,rest) := extra l ws
    let (_,afterScript) := optional (token alpha 4 4) rest
    let (_,afterArea) := optional region afterScript
    let (_,afterVariants) := run variant afterArea
    decide (language .rfc5646 l ext) && suffix afterVariants

private theorem sound_normal (l : Subtag) (ws : Words)
    (ok : normalTag (l :: ws) = true) : normal .rfc5646 (l :: ws) := by
  have he := extra_ok l ws
  rw [normalTag] at ok
  generalize extra l ws = u at he ok
  obtain ⟨xs,rest⟩ := u
  dsimp only at ok
  have hs := optional_ok (token alpha 4 4) rest
  generalize optional (token alpha 4 4) rest = u at hs ok
  obtain ⟨s,r⟩ := u
  dsimp only at ok
  have ha := optional_ok region r
  generalize optional region r = u at ha ok
  obtain ⟨a,vs⟩ := u
  dsimp only at ok
  have hv := run_ok variant vs
  generalize run variant vs = u at hv ok
  obtain ⟨v,last⟩ := u
  obtain ⟨hl,hx⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨es,p,eq,hx,hp⟩ := (suffix_iff last).mp hx
  refine ⟨⟨xs,s,a,v,es,p⟩,?_,of_decide_eq_true hl,hs.2,ha.2,hv.2,hx,hp⟩
  simp only at he hs ha hv
  simp only [Tail.words,he,hs.1,ha.1,hv.1,eq,List.append_assoc]

private theorem complete_normal (l : Subtag) (t : Tail)
    (h : language .rfc5646 l t.extlang) (ht : t.allowed) :
    normalTag (l :: t.words) = true := by
  have s := optional_exact _ t.script _ ht.1 (script_stop t ht)
  have a := optional_exact _ t.area _ ht.2.1 (region_stop t ht)
  have v := run_exact _ t.variants _ ht.2.2.1 (variants_stop ht.2.2.2.1 ht.2.2.2.2)
  rw [normalTag,extra_exact l t h ht]
  simp only [List.append_assoc] at s a v ⊢
  simp only [s,a,v,decide_eq_true h,Bool.true_and]
  exact (suffix_iff _).mpr ⟨_,_,rfl,ht.2.2.2⟩

theorem normalTag_iff (ws : Words) : normalTag ws = true ↔ normal .rfc5646 ws := by
  cases ws with
  | nil => simp [normalTag,normal]
  | cons l ws =>
    refine ⟨sound_normal l ws,?_⟩
    rintro ⟨t,rfl,h,ht⟩
    exact complete_normal l t h ht

/-- OWL 2's langtag production, without the two extra alternatives. -/
def ordinary (s : String) : Bool := normalTag (parts s)

theorem ordinary_iff (v : Edition) (s : String) : ordinary s = true ↔ langtag v s := by
  have eq : normal .rfc5646 (parts s) ↔ normal v (parts s) := by
    cases v <;> simp only [normal_iff]
  rw [ordinary,normalTag_iff,eq,langtag]
  exact ⟨fun h => ⟨spelling_of_normal s h,h⟩,And.right⟩

private def common (ws : Words) := normalTag ws || privateTag ws

private theorem common_iff (v : Edition) (s : String) : common (parts s) = true ↔
    spelling s ∧ (normal v (parts s) ∨ privateUse (parts s)) := by
  have eq : normal .rfc5646 (parts s) ↔ normal v (parts s) := by
    cases v <;> simp only [normal_iff]
  rw [common,Bool.or_eq_true,normalTag_iff,eq,privateTag_iff]
  exact ⟨fun h => ⟨h.elim (spelling_of_normal s) (spelling_of_private s),h⟩,And.right⟩

/-- The September 2009 well-formedness test uses the 26 forms in
Figure 1. Registration of individual subtags is a validity question. -/
def current (s : String) : Bool :=
  let low := s.toLower
  common (low.toList.splitOn '-') || grandfathered.contains low

theorem current_iff (s : String) : current s = true ↔ languageTagShape .rfc5646 s := by
  change (common (parts s) || grandfathered.contains s.toLower) = true ↔
    spelling s ∧ (normal .rfc5646 (parts s) ∨ privateUse (parts s) ∨ s.toLower ∈ grandfathered)
  rw [common,Bool.or_eq_true,Bool.or_eq_true,normalTag_iff,privateTag_iff,
    List.contains_iff_mem,or_assoc]
  exact ⟨fun h => ⟨spelling_of_grammar s h,h⟩,And.right⟩

private instance (ws : Words) : Decidable (grandfatheredShape ws) := by
  cases ws <;> simp only [grandfatheredShape] <;> infer_instance

/-- In 2006 the ABNF alone can accept a grandfathered shape that
does not correspond to a registration. -/
def shape (v : Edition) (s : String) : Bool :=
  match v with
  | .rfc4646 => common (parts s) || decide (grandfatheredShape (parts s))
  | .rfc5646 => current s

theorem shape_iff (v : Edition) (s : String) : shape v s = true ↔ languageTagShape v s := by
  cases v with
  | rfc5646 => exact current_iff s
  | rfc4646 =>
    change shape .rfc4646 s = true ↔ spelling s ∧
      (normal .rfc4646 (parts s) ∨ privateUse (parts s) ∨ grandfatheredShape (parts s))
    rw [shape,common,Bool.or_eq_true,Bool.or_eq_true,normalTag_iff,← normal_iff,
      privateTag_iff,decide_eq_true_eq,or_assoc]
    exact ⟨fun h => ⟨spelling_of_grammar4646 s h,h⟩,And.right⟩

private instance (s : String) : Decidable (uniqueExtensions s) := by
  unfold uniqueExtensions
  infer_instance

/-- The older processor uses an explicit lookup for grandfathered
registrations. It checks repetition before the private-use part.
The newer processor is independent of this lookup. -/
def formed (v : Edition) (registered : String → Bool) (s : String) : Bool :=
  match v with
  | .rfc4646 =>
    (common (parts s) || registered s.toLower) && decide (uniqueExtensions s)
  | .rfc5646 => current s

theorem formed_iff (v : Edition) (registered : String → Bool) (s : String) :
    formed v registered s = true ↔ wellFormed v (fun t => registered t = true) s := by
  cases v with
  | rfc5646 => exact current_iff s
  | rfc4646 =>
    rw [formed,Bool.and_eq_true,Bool.or_eq_true,common_iff .rfc4646,decide_eq_true_eq]
    rfl

#print axioms normalTag_iff
#print axioms ordinary_iff
#print axioms current_iff
#print axioms shape_iff
#print axioms formed_iff
end L4Factoidal.RDF.Bcp47.Check
