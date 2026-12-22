/-
RDF Concepts 2004 §5.1 XML content within an RDF graph.
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#XMLLiteral-lexical-space
XML 1.0 Second Edition §§2.2, 2.3, 3.1, 3.2 [43].
https://www.w3.org/TR/2000/REC-xml-20001006/#NT-content
Namespaces in XML §§2–5 (1999).
https://www.w3.org/TR/1999/REC-xml-names-19990114/
Canonical XML 1.0 §2.3 and Exclusive XML Canonicalization §3.
https://www.w3.org/TR/2001/REC-xml-c14n-20010315#ProcessingModel
https://www.w3.org/TR/2002/REC-xml-exc-c14n-20020718/

A sufficient fragment. Ordered forests may have several roots and
intervening character data. Elements use the default namespace.
Attributes use no namespace or the predefined xml prefix. There are
no character substitutions, references, comments or processing
instructions in this fragment. The whole forest is selected, with
comments and an empty InclusiveNamespaces PrefixList. The ambient
namespace context for embedding is separate from the output context
of canonicalisation.
-/
import L4Factoidal.OWL.DirectXmlCanonical
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.DS.XmlLiteral.Content

def Data (s : String) : Prop :=
  ∀ c ∈ s.toList, Strings.XmlChar c ∧ c ∉ ['<','>','&','\r']

def Value (s : String) : Prop :=
  ∀ c ∈ s.toList, Strings.XmlChar c ∧ c ∉ ['<','&','"','\t','\n','\r']

/-- ASCII sublanguage of NCName. Names reserved for XML are omitted. -/
def Name (s : String) : Prop :=
  s.toList ≠ [] ∧ (s.toList.headD ' ').isAlpha = true ∧
  (s.toList.take 3).map Char.toLower ≠ ['x','m','l'] ∧
  ∀ c ∈ s.toList, NameUnit c ∧ (c.isAlphanum = true ∨ c ∈ ['_','-','.'])

/-- A small class of absolute namespace URIs. In particular an empty
or a relative URI cannot appear as a default namespace declaration. -/
def Address : List (List Char) → Prop
  | scheme :: [] :: host :: path =>
    (scheme = "http:".toList ∨ scheme = "https:".toList) ∧
    (∀ label ∈ host.splitOn '.', (label.headD ' ').isAlpha = true ∧
      ∀ c ∈ label, c.isAlphanum = true) ∧
    ∀ part ∈ path, ∀ c ∈ part, c.isAlphanum = true ∨ c ∈ ['_','-','.']
  | _ => False

def Namespace (s : String) : Prop :=
  s ≠ "http://www.w3.org/XML/1998/namespace" ∧ s ≠ "http://www.w3.org/2000/xmlns/" ∧
  Address (s.toList.splitOn '/')

structure Attribute where
  name : String
  value : String
  deriving Repr, DecidableEq

namespace Attribute

def Allowed (a : Attribute) : Prop :=
  Value a.value ∧ (Name a.name ∨ (a.name = "xml:lang" ∧ a.value.toList.length = 2 ∧
    ∀ c ∈ a.value.toList, c.isAlpha = true))

/-- The default namespace never qualifies an unprefixed attribute. -/
def expanded (a : Attribute) : String × String :=
  if a.name = "xml:lang" then ("http://www.w3.org/XML/1998/namespace","lang")
  else ("",a.name)

def Before (a b : Attribute) : Prop :=
  a.expanded.1 < b.expanded.1 ∨ (a.expanded.1 = b.expanded.1 ∧ a.expanded.2 < b.expanded.2)

theorem Before.distinct {a b : Attribute} (h : a.Before b) : a.expanded ≠ b.expanded := by
  intro eq
  simp [Before,eq] at h

theorem Before.different {a b : Attribute} (h : a.Before b) : a.name ≠ b.name := by
  intro eq
  exact h.distinct (by simp [expanded,eq])

def spelling (a : Attribute) := " " ++ a.name ++ "=\"" ++ a.value ++ "\""

end Attribute

inductive Forest (N : Type)
  | empty
  | text (s : String) (more : Forest N)
  | element (name : String) (ns : N) (attrs : List Attribute) (inside more : Forest N)
  deriving Repr, DecidableEq

/-- A surface tag carries an optional declaration. An expanded tag
carries its namespace name. -/
abbrev Surface := Forest (Option String)
abbrev Expanded := Forest String

def declaration : Option String → String
  | none => ""
  | some u => " xmlns=\"" ++ u ++ "\""

def spell : Surface → String
  | .empty => ""
  | .text s more => s ++ spell more
  | .element name decl attrs inside more =>
      "<" ++ name ++ declaration decl ++ String.join (attrs.map Attribute.spelling) ++ ">" ++
      spell inside ++ "</" ++ name ++ ">" ++ spell more

/-- XML [39]–[43]. Tag pairing and nesting are enforced by construction.
A namespace declaration cannot also be an ordinary attribute. -/
def Balanced : Surface → Prop
  | .empty => True
  | .text s more => Data s ∧ Balanced more
  | .element name decl attrs inside more =>
    Name name ∧ (∀ u ∈ decl, Namespace u ∧ Value u) ∧
    (∀ a ∈ attrs, a.Allowed) ∧ attrs.Pairwise (fun a b => a.name ≠ b.name) ∧
    Balanced inside ∧ Balanced more

/-- Only the default binding can be read from an ancestor. The binding
of xml is fixed in any namespace-conforming host. The remaining prefix
bindings are immaterial to this grammar. -/
def expand (ambient : String) : Surface → Expanded
  | .empty => .empty
  | .text s more => .text s (expand ambient more)
  | .element name decl attrs inside more =>
    let current := decl.getD ambient
    .element name current attrs (expand current inside) (expand ambient more)

def Resolved : Expanded → Prop
  | .empty => True
  | .text _ more => Resolved more
  | .element _ uri attrs inside more =>
    Namespace uri ∧ attrs.Pairwise (fun a b => a.expanded ≠ b.expanded) ∧
    Resolved inside ∧ Resolved more

/-- A canonical representative of an expanded tree uses attribute
order by namespace URI and then local name, and directly representable
character content. No order on source attributes is presumed. -/
def Ordered : Expanded → Prop
  | .empty => True
  | .text s more => Data s ∧ Ordered more
  | .element name uri attrs inside more =>
    Name name ∧ (Namespace uri ∧ Value uri) ∧
    (∀ a ∈ attrs, a.Allowed) ∧ attrs.Pairwise Attribute.Before ∧
    Ordered inside ∧ Ordered more

/-- The element visibly uses its default namespace. Render just the
change from the nearest rendered ancestor. Siblings share the old
context. xml:lang needs no declaration. -/
def exclusive (parent : Option String) : Expanded → Surface
  | .empty => .empty
  | .text s more => .text s (exclusive parent more)
  | .element name uri attrs inside more =>
    .element name (if parent = some uri then none else some uri) attrs
      (exclusive (some uri) inside) (exclusive parent more)

def canonical (e : Expanded) : String := spell (exclusive none e)

theorem Ordered.balanced {e : Expanded} (h : Ordered e) (p : Option String) :
    Balanced (exclusive p e) := by
  induction e generalizing p with
  | empty => exact True.intro
  | text _ _ ih => exact ⟨h.1,ih h.2 _⟩
  | element n u attrs inside more left right =>
    rw [Ordered] at h
    obtain ⟨name,uri,valid,order,children,siblings⟩ := h
    refine ⟨name,?_,valid,order.imp (fun h => h.different),
      left children _,right siblings _⟩
    intro t ht
    split at ht
    · contradiction
    · exact (Option.some.inj ht) ▸ uri

theorem Ordered.resolved {e : Expanded} (h : Ordered e) : Resolved e := by
  induction e with
  | empty => exact True.intro
  | text _ _ ih => exact ih h.2
  | element n u attrs inside more left right =>
    rw [Ordered] at h
    obtain ⟨_,uri,_,order,children,siblings⟩ := h
    exact ⟨uri.1,order.imp (fun h => h.distinct),
      left children,right siblings⟩

/-- Reconstructing the expanded element names works in any ambient
default namespace at the roots, and under the specified binding below. -/
theorem expand_exclusive (e : Expanded) (host : String) (p : Option String)
    (agree : ∀ v ∈ p, v = host) : expand host (exclusive p e) = e := by
  induction e generalizing p host with
  | empty => rfl
  | text s next ih => rw [exclusive,expand,ih host p agree]
  | element n u attrs inside more left right =>
    have current : (if p = some u then none else some u).getD host = u := by
      split
      · rename_i eq
        exact (agree u eq).symm
      · rfl
    simp only [exclusive,expand,current,left u (some u) (by simp),right host p agree]

theorem any_host (e : Expanded) (host : String) :
    expand host (exclusive none e) = e :=
  expand_exclusive e host none (by simp)

/-- Three distinct predicates for the three §5.1 conditions. The
canonical bytes here are the UTF-8 encoding of the character result. -/
def fragment : Syntax where
  selfContainedContent s := ∃ t, Balanced t ∧ spell t = s
  exclusiveWithComments s := ∃ e, Ordered e ∧ (canonical e).toUTF8 = s.toUTF8
  namespaceSafe s := ∃ t, spell t = s ∧ Balanced t ∧ ∀ host, Resolved (expand host t)

theorem lexical_iff (s : String) :
    fragment.lexical s ↔ ∃ e, Ordered e ∧ canonical e = s := by
  constructor
  · rintro ⟨_,⟨e,ok,bytes⟩,_⟩
    exact ⟨e,ok,String.toByteArray_inj.mp bytes⟩
  · rintro ⟨e,ok,rfl⟩
    exact ⟨⟨_,ok.balanced none,rfl⟩, ⟨e,ok,rfl⟩,
      ⟨_,rfl,ok.balanced none,fun h => (any_host e h).symm ▸ ok.resolved⟩⟩

/-- Every root element has a nonempty default namespace, so the
first attribute-like item is the namespace declaration itself. -/
theorem Ordered.initial {e : Expanded} (ok : Ordered e) : InitialMarkup (canonical e) := by
  intro c cs start
  induction e with
  | empty => simp [canonical,exclusive,spell] at start
  | text s rest ih =>
    rw [Ordered] at ok
    rw [canonical,exclusive,spell,String.toList_append] at start
    cases eq : s.toList with
    | nil => exact ih ok.2 (by simpa [canonical,eq] using start)
    | cons a as =>
      have bad := (ok.1 a (by simp [eq])).2
      rw [eq] at start
      exact (bad (by simp [(List.cons.inj start).1])).elim
  | element n u attrs inside rest _ _ =>
    have name : Name n := ok.1
    have units := name.2.2.2
    cases eq : n.toList with
    | nil => exact (name.1 eq).elim
    | cons a as =>
      have good : NameUnit a := (units a (by simp [eq])).1
      have suffix : ∀ k ∈ as, NameUnit k :=
        fun k hk => (units k (by simp [eq,hk])).1
      simp only [canonical,exclusive,spell,if_neg (show none ≠ some u by simp),declaration,
        String.toList_append,eq,List.append_assoc] at start
      change '<' :: a :: (as ++ _) = '<' :: c :: cs at start
      obtain ⟨rfl,rfl⟩ := List.cons.inj (List.cons.inj start).2
      refine .inr (.inr (.inr ⟨good,as,_,suffix,?_,rfl⟩))
      exact .inr ⟨'x',_,by decide,rfl⟩

theorem canonical_start : CanonicalStart fragment := by
  rintro t ⟨e,h,eq⟩
  rw [← String.toByteArray_inj.mp eq]
  exact h.initial

/-- A larger standard can admit additional trees and spellings. -/
def Included (s : Syntax) : Prop := ∀ t, fragment.lexical t → s.lexical t

theorem Included.render {s : Syntax} (inc : Included s) {e : Expanded} (h : Ordered e) :
    s.lexical (canonical e) :=
  inc _ ((lexical_iff _).mpr ⟨e,h,rfl⟩)

#print axioms canonical_start
#print axioms Ordered.balanced
#print axioms Ordered.resolved
#print axioms expand_exclusive
#print axioms any_host
#print axioms lexical_iff
#print axioms Included.render
end L4Factoidal.OWL.DS.XmlLiteral.Content
