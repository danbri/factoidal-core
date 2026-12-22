/-
Sufficient obstructions to RDF/XML §7.2.14 under an rdf:RDF wrapper.
The XML parser and namespace expansion supply the event observations.
A refusal is proved against the independent projected grammar. Failure
to find an obstruction proves nothing about well-formedness.
-/
import L4Factoidal.RDF.XmlPropertySyntax
import L4Factoidal.XML.Namespaces

namespace L4Factoidal.RDF.XmlPropertyCheck
open XmlPropertySyntax

/-- A finite presentation. Selector order and multiplicity disappear
when interpreted as an attribute predicate. -/
structure Entry where
  keys : List Selector
  children : List Child

def Entry.view (p : Entry) : Property := ⟨fun a => a ∈ p.keys,p.children⟩

def Entry.blocked (p : Entry) (v : Edition) : Bool :=
  match p.keys with
  | [] => decide (Child.element ∈ p.children ∧
      p.children.filter (· == .element) ≠ [.element])
  | a :: ks => ks.any (· != a) ||
    match a with
    | .datatype => decide (Child.element ∈ p.children ∨ v = .rec2004 ∧ p.children = [])
    | .resource | .nodeID => decide (p.children ≠ [])
    | .parseType _ => false

theorem Entry.sound {v : Edition} {p : Entry} (hit : p.blocked v = true) :
    ¬ Production v p.view := by
  intro ok
  unfold Entry.blocked at hit
  split at hit
  next keys =>
    obtain ⟨elem,bad⟩ := of_decide_eq_true hit
    exact bad (ok.unselected (by intro a; simp [Entry.view,keys]) elem)
  next a ks keys =>
    have ha : p.view.has a := by simp [Entry.view,keys]
    rcases Bool.or_eq_true_iff.mp hit with conflict | content
    · obtain ⟨b,hb,ne⟩ := List.any_eq_true.mp conflict
      exact (bne_iff_ne.mp ne) (ok.exclusive (by simp [Entry.view,keys,hb]) ha)
    · cases a with
      | datatype =>
        rcases of_decide_eq_true content with elem | ⟨old,empty⟩
        · exact (ok.typed ha).1 elem
        · exact (ok.typed ha).2 old empty
      | resource => exact of_decide_eq_true content (ok.named (.inl ha))
      | nodeID => exact of_decide_eq_true content (ok.named (.inr ha))
      | parseType => contradiction

theorem Entry.clear {v : Edition} {p : Entry} (h : p.blocked v = false) :
    Production v p.view := by
  unfold Entry.blocked at h
  split at h
  next keys =>
    have bare : p.view.selects none := by intro a; simp [Entry.view,keys]
    by_cases empty : p.children = []
    · exact .empty none trivial bare empty
    by_cases elem : Child.element ∈ p.children
    · refine .resource bare ?_
      apply Decidable.byContradiction
      intro many
      exact of_decide_eq_false h ⟨elem,many⟩
    · exact .literal (.inl bare) empty elem
  next a ks keys =>
    obtain ⟨same,content⟩ := Bool.or_eq_false_iff.mp h
    have attrs : p.view.selects (some a) := by
      intro b
      simp only [Entry.view,keys,List.mem_cons,Option.some.injEq]
      constructor
      · rintro (rfl|hb)
        · rfl
        exact (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr
          (List.any_eq_false.mp same b hb))).symm
      · rintro rfl; exact .inl rfl
    cases a with
    | datatype =>
      have good := of_decide_eq_false content
      by_cases empty : p.children = []
      · refine .empty (some .datatype) ?_ attrs empty
        cases v
        · exact (good (.inr ⟨rfl,empty⟩)).elim
        · rfl
      exact .literal (.inr attrs) empty (fun e => good (.inl e))
    | resource | nodeID =>
      refine .empty _ (by trivial) attrs ?_
      apply Decidable.byContradiction
      intro nonempty
      exact of_decide_eq_false content nonempty
    | parseType value =>
      by_cases literal : value = "Literal"
      · subst value; exact .parseLiteral attrs
      by_cases resource : value = "Resource"
      · subst value; exact .parseResource attrs
      by_cases collection : value = "Collection"
      · subst value; exact .parseCollection attrs
      exact .parseOther value (by simp [literal,resource,collection]) attrs

abbrev Rows := List (List Entry)
def view (r : Rows) : Document := r.map (List.map Entry.view)
def blocked (v : Edition) (r : Rows) : Bool := r.any fun n => n.any (·.blocked v)

theorem blocked_sound {v : Edition} {r : Rows} (hit : blocked v r = true) :
    ¬ Admissible v (view r) := by
  obtain ⟨n,hn,found⟩ := List.any_eq_true.mp hit
  obtain ⟨p,hp,bad⟩ := List.any_eq_true.mp found
  exact fun d => Entry.sound bad (d (n.map Entry.view) (List.mem_map_of_mem hn)
    p.view (List.mem_map_of_mem hp))

/-- Decision procedure for the projection. A projected production leaves
all the omitted RDF/XML constraints to be checked separately. -/
theorem blocked_eq_false_iff {v : Edition} {r : Rows} :
    blocked v r = false ↔ Admissible v (view r) := by
  constructor
  · intro clear n hn p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hn
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have row := Bool.eq_false_iff.mpr (List.any_eq_false.mp clear s hs)
    exact Entry.clear (Bool.eq_false_iff.mpr (List.any_eq_false.mp row q hq))
  · exact fun ok => Bool.eq_false_iff.mpr (fun hit => blocked_sound hit ok)

/-- §§6, 6.1.2 remove XML-reserved names. In a QName the first three
characters test the prefix when present, otherwise the local name. -/
def reservedName (name : String) : Bool :=
  XML.isXmlTargetNameCI (name.take 3).toString

/-- Direct child events outside XML literal content. A nonempty CDATA
section contributes character data even when it contains only spaces. -/
def child : XML.Node → Option Child
  | .element tag .. => if reservedName tag then none else some .element
  | .text s | .cdata s => if s.isEmpty then none else some .text
  | .comment .. | .pi .. => none

private def rdf := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

/-- §6.1.4 compares the concatenated event URI, independently of
the prefix. Of the five historic unqualified attribute names, only
resource and parseType survive this projection. -/
private def selector (scope : XML.NsScope) (a : XML.Attribute) : Option Selector := do
  guard (!reservedName a.name)
  let name ← XML.resolveAttributeName scope a.name
  let key ← match name.namespace_ with
    | some ns => some (ns ++ name.localPart)
    | none =>
      if name.localPart == "resource" || name.localPart == "parseType" then
        some (rdf ++ name.localPart)
      else none
  if key == rdf ++ "datatype" then return .datatype
  if key == rdf ++ "nodeID" then return .nodeID
  if key == rdf ++ "resource" then return .resource
  if key == rdf ++ "parseType" then return .parseType a.value
  none

/-- The scope must include the property's own namespace declarations. -/
def selectors (scope : XML.NsScope) (attrs : List XML.Attribute) : List Selector :=
  attrs.filterMap (selector scope)

private def property (scope : XML.NsScope) : XML.Node → Option Entry
  | .element tag attrs cs => do
    guard (!reservedName tag)
    -- A reserved element has no event of its own. Defer this property
    -- if such an element has children, so that a subtree whose events
    -- we have not projected cannot establish a 2004 empty literal.
    guard (!cs.any fun
      | .element name _ (_ :: _) => reservedName name
      | _ => false)
    let localScope ← XML.applyDeclarations "1.0" scope attrs
    return ⟨selectors localScope attrs,cs.filterMap child⟩
  | _ => none

private def node (scope : XML.NsScope) : XML.Node → Option (List Entry)
  | .element tag attrs cs => do
    guard (!reservedName tag)
    let localScope ← XML.applyDeclarations "1.0" scope attrs
    return cs.filterMap (property localScope)
  | _ => none

/-- Only the wrapped document production on XML 1.0 trees. In
particular no search below the top-level properties for more RDF. -/
def projectRoot (root : XML.Node) : Option Rows := do
  guard (XML.isNamespaceWellFormed "1.0" root)
  let .element tag attrs cs := root | none
  guard (!reservedName tag)
  let scope ← XML.applyDeclarations "1.0" XML.initialScope attrs
  let name ← XML.resolveElementName scope tag
  let ns ← name.namespace_
  guard (ns ++ name.localPart == rdf ++ "RDF")
  return cs.filterMap (node scope)

def project (source : String) : Option Rows := do
  let doc ← (XML.parseXML source).toOption
  guard ((doc.decl.map (·.version)).getD "1.0" == "1.0")
  projectRoot doc.root

def rejectsIn (v : Edition) (source : String) := (project source).any (blocked v)

private def both (r : Rows) := blocked .rec2004 r && blocked .rec2014 r

def rejectsRoot (root : XML.Node) := (projectRoot root).any both
def rejects (source : String) := (project source).any both

theorem soundIn {v : Edition} {source : String} (hit : rejectsIn v source = true) :
    ∃ r, project source = some r ∧ ¬ Admissible v (view r) := by
  unfold rejectsIn at hit
  cases h : project source with
  | none => rw [h] at hit; contradiction
  | some r => exact ⟨r,rfl,blocked_sound (by rw [h] at hit; exact hit)⟩

private theorem excludes {o : Option Rows} (hit : o.any both = true) :
    ∃ r, o = some r ∧ ∀ v, ¬ Admissible v (view r) := by
  cases o with
  | none => contradiction
  | some r =>
    have h := Bool.and_eq_true_iff.mp (show both r = true from hit)
    refine ⟨r,rfl,?_⟩
    intro v
    cases v
    · exact blocked_sound h.1
    · exact blocked_sound h.2

theorem soundRoot {root : XML.Node} (hit : rejectsRoot root = true) :
    ∃ r, projectRoot root = some r ∧ ∀ v, ¬ Admissible v (view r) := excludes hit

theorem sound {source : String} (hit : rejects source = true) :
    ∃ r, project source = some r ∧ ∀ v, ¬ Admissible v (view r) := excludes hit

#print axioms Entry.sound
#print axioms Entry.clear
#print axioms blocked_sound
#print axioms blocked_eq_false_iff
#print axioms soundIn
#print axioms soundRoot
#print axioms sound
end L4Factoidal.RDF.XmlPropertyCheck
