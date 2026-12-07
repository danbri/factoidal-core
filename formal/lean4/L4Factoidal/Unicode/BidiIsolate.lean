/-
L4Factoidal.Unicode.BidiIsolate — text shown as a left-to-right sequence of isolated pieces
(https://github.com/danbri/factoidal-core/issues/1481).

Two places in the browser chrome show text that a page or a person controls inside text
that the browser controls:

* the address field. The WHATWG URL Standard, section "URL rendering", says that a URL is
  shown left to right as a whole, and that bidirectional text in its host and path must not
  change the order of its components (a host label in Hebrew or Arabic cannot move a
  delimiter or another label). `urlPieces` splits a URL at its delimiters; each label or
  segment is one isolate with its own first-strong direction (UAX #9 FSI ... PDI, rule P2
  and P3 inside it), and the pieces are shown in logical order, left to right.
* strings from pages in the chrome (tab titles, page titles in Settings and history, find
  text). Each is one isolate (FSI ... PDI semantics), so it cannot change the order of the
  chrome text around it.

`isolatedOrder` is the display order for both: a list of pieces `[a, b)`, each laid out by
itself with the Unicode Bidirectional Algorithm (`levelsOfChars`, paragraph direction
`auto`, then rule L2), the pieces one after the other. A character that rule X9 removes (a
bidi control inside a URL) keeps the level of its piece, so it is shown, not dropped.

Proved: `pieceOrder_perm` (a piece shows its own characters, each once),
`isolatedOrder_blocks` (the display is the pieces' characters, block after block, in
logical piece order), `isolatedOrder_perm` (with pieces that cover `[0, n)` in order, the
display is a permutation of the positions), `urlDisplayOrder_perm`.

Not done (https://github.com/danbri/factoidal-core/issues/1481): the address field
(`labs/demos/foafnaut/WebShell.lean`, `addressView`, shaped in logical order) and the chrome
strings from pages do not yet draw text in this order. `tests/unicode/run.sh` carries this as
two expected failures (a wiring check: it fails the run when the lab code starts to call
`urlDisplayOrder` or `chromeDisplayOrder`, so that the flip to a real check is not forgotten).
Checks: `L4Factoidal.Unicode.BidiIsolateTests`.
-/
import L4Factoidal.Unicode.BidiTheorems

namespace L4Factoidal.Unicode

/-- The display order of the piece `[a, b)` of `cs`, as positions of `cs`: the piece is laid
out by itself (paragraph direction from its first strong character, P2 and P3), its levels
resolved, and rule L2 applied. A position that X9 removes keeps the paragraph level. -/
def pieceOrder (cs : Array Char) (a b : Nat) : Array Nat :=
  let seg := cs.extract a b
  let (lv, para) := levelsOfChars seg .auto
  let ls := (Array.range seg.size).map fun i => (lv[i]?.getD none).getD para
  (reorderByLevels (Array.range seg.size) ls).map (· + a)

/-- The display order of `cs` cut into `pieces`: each piece by itself (`pieceOrder`), the
pieces left to right in the order given. -/
def isolatedOrder (cs : Array Char) (pieces : List (Nat × Nat)) : Array Nat :=
  (pieces.map fun p => pieceOrder cs p.1 p.2).foldl (· ++ ·) #[]

/-- The characters at which a URL is cut into pieces: the delimiters of its components
(scheme, userinfo, host labels, port, path segments, query, fragment). -/
def urlDelimiter (c : Char) : Bool :=
  c == ':' || c == '/' || c == '.' || c == '?' || c == '#' || c == '@' || c == '&' ||
  c == '=' || c == ';' || c == '[' || c == ']'

/-- `urlPieces` over the characters from position `i`, the current run starting at `start`;
a tail call. -/
def urlPiecesGo : List Char → Nat → Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | [], i, start, acc => if start < i then acc.push (start, i) else acc
  | c :: rest, i, start, acc =>
    if urlDelimiter c then
      urlPiecesGo rest (i + 1) (i + 1) ((if start < i then acc.push (start, i) else acc).push (i, i + 1))
    else urlPiecesGo rest (i + 1) start acc

/-- The pieces of a URL: each delimiter alone, and each maximal run of other characters.
They cover `[0, cs.size)` in order (`urlPieces_cover`). -/
def urlPieces (cs : Array Char) : List (Nat × Nat) := (urlPiecesGo cs.toList 0 0 #[]).toList

/-- The display order of a URL in the address field: left to right, each component
isolated (WHATWG URL Standard, "URL rendering"). -/
def urlDisplayOrder (cs : Array Char) : Array Nat := isolatedOrder cs (urlPieces cs)

/-- The pieces of a line of chrome text with strings from pages in it: `spans` are the
`[a, b)` ranges of the page strings; every other character is a piece by itself (the chrome
text is left to right). -/
def chromePieces (n : Nat) (spans : List (Nat × Nat)) : List (Nat × Nat) :=
  let rec go (i : Nat) (spans : List (Nat × Nat)) (fuel : Nat) (acc : Array (Nat × Nat)) :
      Array (Nat × Nat) :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
      if i ≥ n then acc else
      match spans with
      | (a, b) :: rest =>
        if a == i && i < b then go (min b n) rest fuel (acc.push (i, min b n))
        else if a < i then go i rest fuel acc
        else go (i + 1) spans fuel (acc.push (i, i + 1))
      | [] => go (i + 1) [] fuel (acc.push (i, i + 1))
  (go 0 spans (n + spans.length + 1) #[]).toList

/-- The display order of a line of chrome text with page strings isolated. -/
def chromeDisplayOrder (cs : Array Char) (spans : List (Nat × Nat)) : Array Nat :=
  isolatedOrder cs (chromePieces cs.size spans)

/-! ### Theorems -/

/-- Kind: permutation. Says: a piece `[a, b)` inside the text (`b ≤ cs.size`) is shown as
exactly its own positions `a ..< b`, each once. Does not say: in which order (that is UAX #9
on the piece, measured by the Unicode conformance files). -/
theorem pieceOrder_perm (cs : Array Char) (a b : Nat) (hb : b ≤ cs.size) :
    (pieceOrder cs a b).toList.Perm (List.range' a (b - a)) := by
  unfold pieceOrder
  have hsz : (cs.extract a b).size = b - a := by simp; omega
  simp only []
  have h := (reorderByLevels_perm (Array.range (cs.extract a b).size)
    ((Array.range (cs.extract a b).size).map fun i =>
      (((levelsOfChars (cs.extract a b) .auto).1)[i]?.getD none).getD
        (levelsOfChars (cs.extract a b) .auto).2)).toList
  rw [Array.toList_map]
  refine (h.map (· + a)).trans ?_
  rw [hsz, Array.toList_range, List.range'_eq_map_range]
  exact List.Perm.of_eq (by simp [Nat.add_comm])

theorem foldl_append_toList (l : List (Array Nat)) (acc : Array Nat) :
    (l.foldl (· ++ ·) acc).toList = acc.toList ++ (l.map Array.toList).flatten := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

/-- Kind: block structure. Says: the display of text cut into pieces is the display of the
first piece, then of the second, and so on, in the order of the pieces: no character of one
piece is shown among the characters of another, so a right-to-left string in one piece (a
host label, a page title) cannot move a character of another piece (a delimiter, another
label, the chrome text). Does not say: that the pieces cover the text (`isolatedOrder_perm`
adds that), nor how a host draws the order. -/
theorem isolatedOrder_blocks (cs : Array Char) (pieces : List (Nat × Nat)) :
    (isolatedOrder cs pieces).toList = (pieces.map fun p => (pieceOrder cs p.1 p.2).toList).flatten := by
  unfold isolatedOrder
  rw [foldl_append_toList]
  simp [Function.comp_def]

/-- Pieces that cover `[i, n)` in order, each not empty. -/
def CoverFrom : Nat → Nat → List (Nat × Nat) → Prop
  | i, n, [] => i = n
  | i, n, (a, b) :: rest => a = i ∧ a < b ∧ CoverFrom b n rest

theorem cover_flatten (i n : Nat) (ps : List (Nat × Nat)) (h : CoverFrom i n ps) :
    (ps.map fun p => List.range' p.1 (p.2 - p.1)).flatten = List.range' i (n - i) ∧ i ≤ n := by
  induction ps generalizing i with
  | nil => simp [CoverFrom] at h; subst h; simp
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨ha, hab, hr⟩ := h
    obtain ⟨h1, h2⟩ := ih b hr
    subst ha
    refine ⟨?_, by omega⟩
    simp only [List.map_cons, List.flatten_cons]
    rw [h1]
    have : n - a = (b - a) + (n - b) := by omega
    rw [this, ← List.range'_append_1]
    congr 2; omega

theorem flatten_map_perm {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, (f x).Perm (g x)) : (l.map f).flatten.Perm (l.map g).flatten := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))

/-- Kind: permutation. Says: when the pieces cover `[0, cs.size)` in order, the display holds
each position of the text exactly once. Does not say: that the order inside a piece is the
one UAX #9 requires. -/
theorem isolatedOrder_perm (cs : Array Char) (pieces : List (Nat × Nat))
    (h : CoverFrom 0 cs.size pieces) :
    (isolatedOrder cs pieces).toList.Perm (List.range cs.size) := by
  rw [isolatedOrder_blocks, List.range_eq_range']
  have hc := (cover_flatten 0 cs.size pieces h).1
  have hle : ∀ p ∈ pieces, p.2 ≤ cs.size := by
    have key : ∀ i ps, CoverFrom i cs.size ps → ∀ p ∈ ps, p.2 ≤ cs.size := by
      intro i ps
      induction ps generalizing i with
      | nil => simp
      | cons q rest ih =>
        intro hq p hp
        obtain ⟨a, b⟩ := q
        obtain ⟨_, _, hr⟩ := hq
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (cover_flatten b cs.size rest hr).2
        · exact ih b hr p hp
    exact key 0 pieces h
  rw [Nat.sub_zero] at hc
  rw [← hc]
  exact flatten_map_perm pieces _ _ fun p hp => pieceOrder_perm cs p.1 p.2 (hle p hp)

theorem CoverFrom.append (i m n : Nat) (ps qs : List (Nat × Nat)) (hp : CoverFrom i m ps)
    (hq : CoverFrom m n qs) : CoverFrom i n (ps ++ qs) := by
  induction ps generalizing i with
  | nil => simp [CoverFrom] at hp; subst hp; simpa using hq
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨h1, h2, h3⟩ := hp
    exact ⟨h1, h2, ih b h3⟩

theorem urlPiecesGo_cover (cs : List Char) (i start : Nat) (acc : Array (Nat × Nat))
    (hacc : CoverFrom 0 start acc.toList) (hs : start ≤ i) :
    CoverFrom 0 (i + cs.length) (urlPiecesGo cs i start acc).toList := by
  induction cs generalizing i start acc with
  | nil =>
    simp only [urlPiecesGo, List.length_nil, Nat.add_zero]
    split
    · simp only [Array.toList_push]
      exact CoverFrom.append 0 start i _ _ hacc ⟨rfl, by omega, rfl⟩
    · have : start = i := by omega
      subst this; exact hacc
  | cons c rest ih =>
    simp only [urlPiecesGo, List.length_cons]
    have e : i + (rest.length + 1) = (i + 1) + rest.length := by omega
    rw [e]
    split
    · apply ih _ _ _ _ (Nat.le_refl _)
      split
      · simp only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]
        exact CoverFrom.append 0 start (i + 1) _ _ hacc ⟨rfl, by omega, rfl, by omega, rfl⟩
      · have : start = i := by omega
        subst this
        simp only [Array.toList_push]
        exact CoverFrom.append 0 start (start + 1) _ _ hacc ⟨rfl, by omega, rfl⟩
    · exact ih _ _ _ hacc (by omega)

/-- Kind: coverage. Says: the pieces of a URL cover all of it, in order, with no empty piece. -/
theorem urlPieces_cover (cs : Array Char) : CoverFrom 0 cs.size (urlPieces cs) := by
  have h := urlPiecesGo_cover cs.toList 0 0 #[] rfl (Nat.le_refl 0)
  simpa [urlPieces] using h

/-- Kind: permutation. Says: the address field's display order of a URL (`urlDisplayOrder`)
shows each character of the URL exactly once; by `isolatedOrder_blocks` the characters of each
host label and path segment are shown together, in the place of that component, left to right
in the URL's order, so right-to-left text cannot move a delimiter or another component. Does
not say: that the address field draws this order today (it does not; expected failure in
`tests/unicode/run.sh`, issue https://github.com/danbri/factoidal-core/issues/1481), nor that the
order inside a component is the UAX #9 order (measured, not proved). -/
theorem urlDisplayOrder_perm (cs : Array Char) :
    (urlDisplayOrder cs).toList.Perm (List.range cs.size) :=
  isolatedOrder_perm cs _ (urlPieces_cover cs)

end L4Factoidal.Unicode
