/-
RDF 1.2 Semantics §§8–9, Candidate Recommendation Draft 10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

The executable generalisation step uses a different blank node for each
distinct generalised term and shares it across all rows mentioning that
term. Show that one extension of the original assignment satisfies all
those rows together. In particular, rdfD1 and rdfs14 apply inside nested
triple terms. The extra rdfs14a witness exists even for an empty graph.
-/
import L4Factoidal.RDF.Spec12Regimes
import L4Factoidal.RDF.Spec12Interpolation
import L4Factoidal.RDF.GraphRefinement
import L4Factoidal.RDF.EntailmentGeneralize
import L4Factoidal.RDF.WriterLabels

namespace L4Factoidal.RDF.Spec12
open L4Factoidal.RDFS

variable {i : Model} {g : Graph} {D : List WfIri} {props : Bool}

/-! ## The denotation of each generalised term -/

/-- A defined triple term requires a defined object. -/
private theorem mentioned_value (a : Assignment i) (x : Term) :
    ∀ {o : Term} {v : i.Carrier}, TermAppearsIn x o → value i a o = some v →
      ∃ y, value i a x = some y
  | .iri _, v, h, hv
  | .literal _, v, h, hv
  | .bnode _, v, h, hv => by
    simp only [TermAppearsIn] at h
    exact ⟨v, h ▸ hv⟩
  | .tripleTerm _ _ _, v, h, hv => by
    simp only [TermAppearsIn] at h
    rcases h with rfl | occurs
    · exact ⟨v, hv⟩
    · rw [value, Option.bind_eq_some_iff] at hv
      obtain ⟨_, ho, _⟩ := hv
      exact mentioned_value a x occurs ho

private theorem typed_value (typing : Typing i (fun d => d ∈ D) props)
    {a : Assignment i} (sat : ∀ t ∈ g, Holds i a t)
    {x : Term} {c : WfIri} (key : (x, c) ∈ generalisedTermsOf D props g) :
    ∃ v, value i a x = some v ∧ i.IEXT (i.IS rdfType) v (i.IS c) := by
  obtain ⟨t, ht, h⟩ := mem_generalisedTermsOf key
  obtain ⟨appears, kind⟩ := mem_generalisableTerms h
  obtain ⟨_, ho, _⟩ := sat t ht
  obtain ⟨v, hv⟩ := mentioned_value a x appears ho
  refine ⟨v, hv, ?_⟩
  rcases kind with ⟨l, rfl, rfl, known⟩ | ⟨hp, rfl, s, p, o, rfl⟩
  · exact typing.literal l v known hv
  · apply typing.proposition hp v
    rw [value, Option.bind_eq_some_iff] at hv
    obtain ⟨y, _, hit⟩ := hv
    exact ⟨_, _, y, hit⟩

/-! ## One simultaneous assignment -/

/-- Exactly the table used by `surrogateTriples`. -/
private def entries (D : List WfIri) (props : Bool) (g : Graph) :=
  (generalisedTermsOf D props g).zipIdx.map
    (fun (k, n) => (k.1, k.2, freshLabelPrefix g ++ toString n))

private theorem entry_index {x : Term} {c : WfIri} {b : BNodeId}
    (h : (x, c, b) ∈ entries D props g) :
    ∃ n, ((x, c), n) ∈ (generalisedTermsOf D props g).zipIdx ∧
      b = freshLabelPrefix g ++ toString n := by
  obtain ⟨⟨⟨t,d⟩, n⟩, hi, eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  exact ⟨n, hi, rfl⟩

private theorem entry_unique {x x' : Term} {c c' : WfIri} {b : BNodeId}
    (first : (x, c, b) ∈ entries D props g) (second : (x', c', b) ∈ entries D props g) :
    (x, c) = (x', c') := by
  obtain ⟨n, hn, e⟩ := entry_index first
  obtain ⟨m, hm, e'⟩ := entry_index second
  have eq := toString_nat_inj ((String.append_right_inj _).mp (e.symm.trans e'))
  subst m
  exact (List.mem_zipIdx hn).2.2.trans (List.mem_zipIdx hm).2.2.symm

private theorem suffix_ne_empty (s : String) (n : Nat) : s ++ toString n ≠ s := by
  intro h
  have he : toString n = "" :=
    (String.append_right_inj s).mp (h.trans String.append_empty.symm)
  exact Nat.toDigits_ne_nil (by rw [← toList_toString_nat n, he, String.toList_empty])

/-- The unnumbered prefix is reserved for rdfs14a. All numbered labels
are fresh, and their indices determine their terms and classes uniquely.
Choose a value per label, imposing all applicable constraints together. -/
private theorem extend_assignment (typing : Typing i (fun d => d ∈ D) props)
    {a : Assignment i} (sat : ∀ t ∈ g, Holds i a t) :
    ∃ a' : Assignment i,
      (∀ b, (∀ s : String, b ≠ freshLabelPrefix g ++ s) → a' b = a b) ∧
      (∀ x c b, (x, c, b) ∈ entries D props g →
        value i a x = some (a' b).val ∧ i.IEXT (i.IS rdfType) (a' b).val (i.IS c)) ∧
      (props = true → i.IEXT (i.IS rdfType) (a' (freshLabelPrefix g)).val
        (i.IS rdfsProposition)) := by
  have perLabel (b : BNodeId) : ∃ v : {z // i.IR z},
      ((∀ s : String, b ≠ freshLabelPrefix g ++ s) → v = a b) ∧
      (∀ x c, (x, c, b) ∈ entries D props g →
        value i a x = some v.val ∧ i.IEXT (i.IS rdfType) v.val (i.IS c)) ∧
      (b = freshLabelPrefix g → props = true →
        i.IEXT (i.IS rdfType) v.val (i.IS rdfsProposition)) := by
    by_cases numbered : ∃ x c, (x, c, b) ∈ entries D props g
    · obtain ⟨x, c, h⟩ := numbered
      obtain ⟨n, hn, eq⟩ := entry_index h
      obtain ⟨v, hv, ty⟩ := typed_value typing sat (List.fst_mem_of_mem_zipIdx hn)
      refine ⟨⟨v, (i.extension ty).1⟩, fun out => False.elim (out _ eq), ?_, ?_⟩
      · intro x' c' h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (entry_unique h h')
        exact ⟨hv, ty⟩
      · exact fun e => False.elim (suffix_ne_empty _ _ (eq.symm.trans e))
    · have noKey (x : Term) (c : WfIri) (h : (x, c, b) ∈ entries D props g) : False :=
        numbered ⟨x, c, h⟩
      by_cases eq : b = freshLabelPrefix g
      · obtain ⟨v, hv⟩ := (i.domain _ _ _).mpr
          ⟨i.inhabited, typing.typeProperty, i.inhabited⟩
        exact ⟨⟨v, i.proposition hv⟩, fun out => False.elim (out "" (by simp [eq])),
          fun x c h => False.elim (noKey x c h),
          fun _ hp => typing.proposition hp v ⟨_, _, _, hv⟩⟩
      · exact ⟨a b, fun _ => rfl, fun x c h => False.elim (noKey x c h),
          fun e => False.elim (eq e)⟩
  exact ⟨fun b => (perLabel b).choose, fun b => (perLabel b).choose_spec.1,
    fun x c b => (perLabel b).choose_spec.2.1 x c, (perLabel _).choose_spec.2.2 rfl⟩

/-! ## Original and substituted triples -/

private theorem same_subject {a a' : Assignment i} {s : Subject}
    (agree : ∀ b, s = .bnode b → a' b = a b) : subject i a' s = subject i a s := by
  cases s with
  | iri _ => rfl
  | bnode b => rw [subject, subject, agree b rfl]

/-- Extending the assignment leaves the original term unchanged.
Replacing a term by a blank node assigned its value also preserves every
outer IT application, including its definedness. -/
private theorem same_object {a a' : Assignment i} (t : Term)
    (agree : ∀ b, TermMentionsBnode b t → a' b = a b) :
    value i a' t = value i a t ∧
    ∀ x b, value i a x = some (a' b).val →
      value i a' (termSubst x (.bnode b) t) = value i a t := by
  induction t with
  | iri _ | literal _ =>
    refine ⟨rfl, ?_⟩
    intro x b hx
    simp only [termSubst]
    split
    · subst x; exact hx.symm
    · rfl
  | bnode k =>
    have eq : value i a' (.bnode k) = value i a (.bnode k) := by
      rw [value, value, agree k rfl]
    refine ⟨eq, ?_⟩
    intro x b hx
    simp only [termSubst]
    split
    · subst x; exact hx.symm
    · exact eq
  | tripleTerm s p o ih =>
    have hs := same_subject (i := i) (s := s) (a := a) (a' := a')
      (fun k he => agree k (Or.inl he))
    obtain ⟨ho, subst⟩ := ih (fun k hm => agree k (Or.inr hm))
    constructor
    · rw [value, value, hs, ho]
    · intro x b hx
      rw [termSubst]
      split
      · subst x; exact hx.symm
      · rw [value, value, hs, subst x b hx]

/-- Graph-level soundness of the actual surrogate generation, with no
order or uniqueness hypothesis on the finite input. The premise includes
the selected typing conditions, independent of the closure algorithm. -/
theorem surrogateTriples_sound (typing : Typing i (fun d => d ∈ D) props)
    (h : Satisfies i (.ofList g)) :
    Satisfies i (.ofList (g ++ surrogateTriples D props g)) := by
  obtain ⟨a, sat⟩ := h
  obtain ⟨a', keep, typed, prop⟩ := extend_assignment (g := g) typing sat
  have agrees (u : Triple) (hu : u ∈ g) :
      Holds i a' u ∧ ∀ x b, value i a x = some (a' b).val →
        Holds i a' ⟨u.s, u.p, replaceTermIn x (.bnode b) u.o⟩ := by
    have hs : subject i a' u.s = subject i a u.s := by
      apply same_subject
      intro k hk
      apply keep k
      intro s e
      exact (freshLabelPrefix_fresh g s u hu).1 (e ▸ hk)
    obtain ⟨ho, subst⟩ := same_object (i := i) (a := a) (a' := a') u.o (by
      intro k hk
      apply keep k
      intro s e
      exact (freshLabelPrefix_fresh g s u hu).2 (e ▸ hk))
    obtain ⟨v, hv, ext⟩ := sat u hu
    rw [← hs] at ext
    exact ⟨⟨v, ho.trans hv, ext⟩, fun x b hx => ⟨v, by
      dsimp only
      rw [replaceTermIn_eq_termSubst, subst x b hx, hv], ext⟩⟩
  refine ⟨a', ?_⟩
  intro t member
  rw [GraphDen.mem_ofList, List.mem_append] at member
  rcases member with orig | added
  · exact (agrees _ orig).1
  unfold surrogateTriples at added
  simp only [List.mem_append] at added
  rcases added with (cls | repl) | extra
  · obtain ⟨⟨x, c, b⟩, keyed, rfl⟩ := List.mem_map.mp cls
    exact ⟨_, rfl, (typed x c b keyed).2⟩
  · obtain ⟨u, hu, row⟩ := List.mem_flatMap.mp repl
    obtain ⟨⟨x, c, b⟩, keyed, eq⟩ := List.mem_filterMap.mp row
    dsimp only at eq
    split at eq
    · cases eq
      exact (agrees u hu).2 x b (typed x c b keyed).1
    · cases eq
  · split at extra
    · rename_i hp
      obtain rfl := List.mem_singleton.mp extra
      exact ⟨_, rfl, prop hp⟩
    · cases extra

/-- The augmented graph has exactly the same models. Restriction to the
input works with the very same assignment. -/
theorem surrogateTriples_iff (typing : Typing i (fun d => d ∈ D) props) :
    Satisfies i (.ofList (g ++ surrogateTriples D props g)) ↔ Satisfies i (.ofList g) :=
  ⟨fun ⟨a, h⟩ => ⟨a, fun t ht => h t (List.mem_append_left _ ht)⟩,
    surrogateTriples_sound typing⟩

/-- Reordering or duplicating input triples can change the spelling of
fresh labels. Satisfaction depends only on the set of input triples. -/
theorem surrogateTriples_congr {g' : Graph} (typing : Typing i (fun d => d ∈ D) props)
    (same : GraphDen.ofList g = .ofList g') :
    Satisfies i (.ofList (g ++ surrogateTriples D props g)) ↔
    Satisfies i (.ofList (g' ++ surrogateTriples D props g')) := by
  rw [surrogateTriples_iff typing, surrogateTriples_iff typing, same]

/-- rdfD1 introduces only witnesses for recognised literals. -/
theorem generalize_rdf_sound (typing : Typing i (fun d => d ∈ D) false)
    (sat : Satisfies i (.ofList g)) :
    Satisfies i (.ofList (Regime.rdf.generalize D g)) :=
  surrogateTriples_sound typing sat

/-- With the proposition condition, rdfs14 and rdfs14a can share the
same extended assignment with every rdfD1 witness. -/
theorem generalize_rdfs_sound (typing : Typing i (fun d => d ∈ D) true)
    (sat : Satisfies i (.ofList g)) :
    Satisfies i (.ofList (Regime.rdfs.generalize D g)) :=
  surrogateTriples_sound typing sat

/-! ## Entailment under a fixed datatype map

Every datatype selected for the executable step must be recognised.
The map may recognise additional datatypes. -/

variable {M : DatatypeMap} {h : Graph}

theorem generalize_rdf_entails (known : ∀ d ∈ D, M.recognises d) :
    EntailsUnder M Rdf (.ofList g) (.ofList (Regime.rdf.generalize D g)) :=
  fun _ hi => generalize_rdf_sound (hi.witnessTyping known)

theorem generalize_rdfs_entails (known : ∀ d ∈ D, M.recognises d) :
    EntailsUnder M Rdfs (.ofList g) (.ofList (Regime.rdfs.generalize D g)) :=
  fun _ hi => generalize_rdfs_sound (hi.witnessTyping known)

/-- Compose witness introduction with the finite substitution search.
This covers a successful match before any additional closure steps. -/
private theorem match_after {cond : DModel M → Prop} {xs : Graph}
    (step : EntailsUnder M cond (.ofList g) (.ofList xs))
    (matchOk : simpleEntails xs h = true) :
    EntailsUnder M cond (.ofList g) (.ofList h) :=
  fun i hi sat => interpolationSound ((simpleEntails_iff_instance _ _).mp matchOk)
    i.toModel (step i hi sat)

theorem generalize_rdf_match (known : ∀ d ∈ D, M.recognises d)
    (matchOk : simpleEntails (Regime.rdf.generalize D g) h = true) :
    EntailsUnder M Rdf (.ofList g) (.ofList h) :=
  match_after (generalize_rdf_entails known) matchOk

theorem generalize_rdfs_match (known : ∀ d ∈ D, M.recognises d)
    (matchOk : simpleEntails (Regime.rdfs.generalize D g) h = true) :
    EntailsUnder M Rdfs (.ofList g) (.ofList h) :=
  match_after (generalize_rdfs_entails known) matchOk

#print axioms surrogateTriples_sound
#print axioms surrogateTriples_congr
#print axioms generalize_rdf_sound
#print axioms generalize_rdfs_sound
#print axioms generalize_rdf_entails
#print axioms generalize_rdfs_entails
#print axioms generalize_rdf_match
#print axioms generalize_rdfs_match

namespace GeneralizeExamples

/- A single match needs two nested proposition witnesses and the same
literal witness both inside the innermost term and outside it. The input
blank node occurs in an embedded subject and an asserted subject. -/
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def text : Term := .literal (Literal.string "v")
private def nested (o : Term) : Term :=
  .tripleTerm (.bnode "_0") p (.tripleTerm (.iri p) q o)
private def premise : Graph :=
  [⟨.iri q, p, nested text⟩, ⟨.bnode "_0", q, text⟩]
private def goal : Graph :=
  [⟨.iri q, p, .bnode "outer"⟩, ⟨.bnode "outer", rdfType, .iri rdfsProposition⟩,
   ⟨.iri q, p, .tripleTerm (.bnode "_0") p (.bnode "inner")⟩,
   ⟨.bnode "inner", rdfType, .iri rdfsProposition⟩,
   ⟨.iri q, p, nested (.bnode "v")⟩, ⟨.bnode "_0", q, .bnode "v"⟩,
   ⟨.bnode "v", rdfType, .iri xsdString⟩]

#guard simpleEntails (Regime.rdfs.generalize [xsdString] premise) goal
#guard simpleEntails (Regime.rdfs.generalize [xsdString] (premise.reverse ++ premise)) goal
#guard !simpleEntails (Regime.rdf.generalize [xsdString] premise) goal
#guard !simpleEntails (Regime.rdfs.generalize [xsdString] premise)
  (goal ++ [⟨.bnode "v", rdfType, .iri rdfsProposition⟩])

end GeneralizeExamples

end L4Factoidal.RDF.Spec12
