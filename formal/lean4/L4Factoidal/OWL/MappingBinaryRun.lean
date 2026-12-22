/-
OWL 2 mapping to RDF graphs, Tables 16–18. After expression matching
a residual may consist of ordinary single-triple axioms and legacy
rows. In the absence of annotation priority conflicts, process the
ordinary rows in one pass. All triples remain available to the general
reader when this attempt fails.
-/
import L4Factoidal.OWL.MappingAxiomRunCheck

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct Struct.Structural Axioms

private theorem peel {a : Assignments} {s : ANN.Rows} {t : Triple} {ts : List Triple}
    {b : Axiom} {out : Axioms.Result} {residual : GraphDen}
    (free : quiet s (t :: ts) = true) (fresh : t ∉ ts) (plain : carrier t = none)
    (body : Binary a ⟨t,b⟩) (more : Run a s.den.ann (.ofList ts) out residual) :
    Run a s.den.ann (.ofList (t :: ts)) (insertId (axiomId b) out) residual := by
  let m : Pattern := ⟨⟨t,b⟩,∅,none⟩
  have foot : m.triples = {t} := by
    apply GraphDen.ext
    intro u
    simp [m,Pattern.triples,Pattern.extra]
  have next : Next a s.den.ann (.ofList (t :: ts)) m := by
    refine ⟨⟨.inl ⟨body,rfl⟩,?_,?_⟩,.inr (quiet_sound free a)⟩
    · have hd : m.direct = none := by simp [m, Pattern.direct,plain]
      rw [hd,Via]
      exact .inr ⟨quiet_no_frame free _,rfl⟩
    · rw [foot]
      intro u hu
      change u = t at hu
      exact hu ▸ List.mem_cons_self
  have id : m.result s.den.ann = axiomId b := by
    have empty : get s.den.ann none = images annotationId [] := by
      funext x
      simp [Axioms.get,images,image,members]
    simp only [m,Pattern.result,empty,← axiomId_decorate,← body.unannotated,decorate_self]
  have diff : remove (.ofList (t :: ts)) m.triples = .ofList ts := by
    rw [foot]
    apply GraphDen.ext
    intro u
    change (u ∈ t :: ts ∧ u ≠ t) ↔ u ∈ ts
    simp only [List.mem_cons]
    grind
  rw [← id]
  exact .step next (by rw [diff]; exact more)

private theorem runPlain {a : Assignments} {s : ANN.Rows} {xs rest : List Triple} {bs : List Axiom}
    (free : quiet s (xs ++ rest) = true) (uniq : (xs ++ rest).Nodup)
    (plain : ∀ t ∈ xs, carrier t = none) (stop : legacyOnly a rest = true)
    (ok : xs.mapM (binary a) = some bs) :
    Run a s.den.ann (.ofList (xs ++ rest)) (images axiomId bs) (.ofList rest) := by
  induction xs generalizing bs with
  | nil =>
    simp at ok
    subst bs
    rw [images_nil,List.nil_append]
    exact .done (legacyOnly_sound stop)
  | cons t ts ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,hb,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,hy,e⟩ := Option.bind_eq_some_iff.mp tail
    cases e
    rw [images_cons,List.cons_append]
    rw [List.cons_append,List.nodup_cons] at uniq
    apply peel free uniq.1 (plain _ List.mem_cons_self) (binary_sound hb)
    rw [List.cons_append,quiet,List.all_cons,Bool.and_eq_true] at free
    exact ih free.2 uniq.2 (fun _ h => plain _ (List.mem_cons_of_mem _ h)) hy

/-- Leave carrier nodes and possible compound main triples to the
general reader. The two filters preserve the order within each group. -/
def batch (a : Assignments) (s : ANN.Rows) (xs : List Triple) :
    Option (Extraction a s xs) := do
  let early := fun t => !legacyOnly a [t]
  let ts := xs.eraseDups
  let front := ts.filter early
  let rest := ts.filter (fun t => !early t)
  if free : quiet s (front ++ rest) then
    if simple : front.all (fun t => (carrier t).isNone &&
        ![owlPropertyChainAxiom,owlHasKey,owlDisjointUnionOf].contains t.p) then
      match ok : front.mapM (binary a) with
      | none => none
      | some bs =>
        let last ← runLegacy a rest
        have perm : (front ++ rest).Perm ts := List.filter_append_perm early ts
        have same : GraphDen.ofList (front ++ rest) = .ofList xs :=
          GraphDen.ofList_eq_iff.mpr fun _ => perm.mem_iff.trans List.mem_eraseDups
        have plain : ∀ t ∈ front, carrier t = none := fun t ht =>
          Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp simple t ht)).1
        have stop : legacyOnly a rest = true := by
          apply List.all_eq_true.mpr
          intro t ht
          have h := (List.mem_filter.mp ht).2
          simpa [early,legacyOnly] using h
        have unique := perm.nodup_iff.mpr (eraseDups_nodup xs)
        return ⟨bs,last.val,rest,by rw [←same]; exact runPlain free unique plain stop ok,last.property⟩
    else none
  else none

def extractAll (a : Assignments) (s : ANN.Rows) (xs : List Triple) :
    Option (Extraction a s xs) :=
  batch a s xs <|> extract a s xs

#print axioms batch
#print axioms extractAll
end L4Factoidal.OWL.Mapping.Match
