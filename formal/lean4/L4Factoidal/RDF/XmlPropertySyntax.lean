/-
RDF/XML Syntax, Recommendations 10 February 2004 and 25 February 2014,
§§6.1.2–6.1.5, 7.2.2–7.2.7, 7.2.8–7.2.31.
https://www.w3.org/TR/2004/REC-rdf-syntax-grammar-20040210/#propertyElt
https://www.w3.org/TR/2014/REC-rdf-syntax-grammar-20140225/#propertyElt

Necessary conditions on the XML events in an rdf:RDF document. Only
immediate node children and their immediate properties are projected.
In particular the inside of an XML literal is not another property
list. Element names, ID uniqueness, attribute values other than
parseType, nested productions and graph construction are left open.
The conditions suffice for exclusions. Success alone proves no parse.
-/
namespace L4Factoidal.RDF.XmlPropertySyntax

inductive Edition
  | rec2004
  | rec2014
  deriving DecidableEq, Repr

/-- Project attribute events to the four object-selection attributes.
They are core syntax terms (§7.2.2) and cannot also be propertyAttr
(§§7.2.7, 7.2.25). rdf:ID can accompany any of the seven productions. -/
inductive Selector
  | datatype
  | resource
  | nodeID
  | parseType (value : String)
  deriving DecidableEq, Repr

/-- A nonempty run of character data can be observed in several
pieces. Comments and processing instructions are invisible here. -/
inductive Child
  | element
  | text
  deriving DecidableEq, Repr

structure Property where
  has : Selector → Prop
  children : List Child

def Property.selects (p : Property) (k : Option Selector) : Prop :=
  ∀ a, p.has a ↔ k = some a

/-- §7.2.21 as printed. The 2004 omission of datatypeAttr is recorded
in https://www.w3.org/2001/sw/RDFCore/errata#datatyped-empty-literals.
The 2014 grammar admits it on an empty property. -/
def EmptySelector (v : Edition) : Option Selector → Prop
  | none | some .resource | some .nodeID => True
  | some .datatype => v = .rec2014
  | some (.parseType _) => False

/-- The seven alternatives of §7.2.14 projected to these events.
Resource properties allow whitespace around one node. The projection
forgets whether surrounding text is whitespace. The parseType cases
leave their content open, including §7.2.17 XML literal material. -/
inductive Production (v : Edition) (p : Property) : Prop
  | resource (attrs : p.selects none)
      (one : p.children.filter (· == .element) = [.element])
  | literal (attrs : p.selects none ∨ p.selects (some .datatype))
      (text : p.children ≠ []) (only : .element ∉ p.children)
  | parseLiteral (attrs : p.selects (some (.parseType "Literal")))
  | parseResource (attrs : p.selects (some (.parseType "Resource")))
  | parseCollection (attrs : p.selects (some (.parseType "Collection")))
  | parseOther (value : String)
      (other : value ∉ ["Resource","Literal","Collection"])
      (attrs : p.selects (some (.parseType value)))
  | empty (k : Option Selector) (allowed : EmptySelector v k)
      (attrs : p.selects k) (empty : p.children = [])

/-- For a document with the rdf:RDF wrapper, §§7.2.8–7.2.13 require
each element child to be a node element and each element child of
those nodes to be a property. These are ordered XML sequences. -/
abbrev Document := List (List Property)
def Admissible (v : Edition) (doc : Document) : Prop :=
  ∀ node ∈ doc, ∀ p ∈ node, Production v p

variable {v : Edition} {p : Property}

theorem Production.selector (h : Production v p) : ∃ k, p.selects k := by
  cases h with
  | literal attrs _ _ => exact attrs.elim (fun a => ⟨_,a⟩) (fun a => ⟨_,a⟩)
  | resource attrs _ | parseLiteral attrs | parseResource attrs | parseCollection attrs
  | parseOther _ _ attrs | empty _ _ attrs _ => exact ⟨_,attrs⟩

theorem Production.exclusive (h : Production v p) {a b : Selector}
    (ha : p.has a) (hb : p.has b) : a = b := by
  obtain ⟨_,attrs⟩ := h.selector
  exact Option.some.inj (((attrs a).mp ha).symm.trans ((attrs b).mp hb))

/-- An element child excludes every interpretation of the datatype IRI,
including the XMLLiteral IRI. XML markup inside a parseType literal is
a separate grammar case. -/
theorem Production.typed (h : Production v p) (dt : p.has .datatype) :
    .element ∉ p.children ∧ (v = .rec2004 → p.children ≠ []) := by
  cases h with
  | literal _ nonempty only => exact ⟨only,fun _ => nonempty⟩
  | empty k allowed attrs empty =>
    rw [(attrs _).mp dt] at allowed
    simp [empty,show v = .rec2014 from allowed]
  | resource attrs _ | parseLiteral attrs | parseResource attrs
  | parseCollection attrs | parseOther _ _ attrs => cases (attrs _).mp dt

theorem Production.unselected (h : Production v p) (bare : p.selects none)
    (child : .element ∈ p.children) :
    p.children.filter (· == .element) = [.element] := by
  have conflict (k : Selector) (attrs : p.selects (some k)) : False := by
    cases (bare k).mp ((attrs k).mpr rfl)
  cases h with
  | resource _ one => exact one
  | literal _ _ only => contradiction
  | empty _ _ _ empty => simp [empty] at child
  | parseLiteral attrs | parseResource attrs | parseCollection attrs
  | parseOther _ _ attrs => exact (conflict _ attrs).elim

theorem Production.named (h : Production v p) (key : p.has .resource ∨ p.has .nodeID) :
    p.children = [] := by
  have conflict (k : Option Selector) (attrs : p.selects k)
      (ne : k ≠ some .resource) (nn : k ≠ some .nodeID) : False :=
    key.elim (fun x => ne ((attrs _).mp x)) (fun x => nn ((attrs _).mp x))
  cases h with
  | empty _ _ _ e => exact e
  | literal attrs _ _ =>
    rcases attrs with a | a <;> exact (conflict _ a (by decide) (by decide)).elim
  | resource attrs _ | parseLiteral attrs | parseResource attrs
  | parseCollection attrs | parseOther _ _ attrs =>
    exact (conflict _ attrs (by simp) (by simp)).elim

theorem excludes_typed_element {doc : Document} {node : List Property}
    (n : node ∈ doc) (q : p ∈ node) (dt : p.has .datatype)
    (child : .element ∈ p.children) : ¬ Admissible v doc :=
  fun d => ((d node n p q).typed dt).1 child

#print axioms Production.selector
#print axioms Production.exclusive
#print axioms Production.typed
#print axioms Production.unselected
#print axioms Production.named
#print axioms excludes_typed_element
end L4Factoidal.RDF.XmlPropertySyntax
