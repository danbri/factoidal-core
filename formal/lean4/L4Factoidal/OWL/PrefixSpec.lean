/-
OWL 2 Structural Specification (Second Edition) §§2.4, 3.7 and Table 2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Functional-Style_Syntax
SPARQL Query Language for RDF (2008), PNAME_NS and [95]–[99].
https://www.w3.org/TR/2008/REC-rdf-sparql-query-20080115/#rPNAME_NS

These are conditions on written declarations. Identical occurrences can
violate §3.7, so declarations are counted before passing to a binding
relation. The absolute IRI predicate is a parameter. Its intended meaning
is the RFC 3987 IRI production, including an optional fragment.
-/
namespace L4Factoidal.OWL.FS.Prefix

/-- The prefix name consists of the first string followed by the colon.
Thus "" represents the default prefix ":". The second string contains
the IRI without its angle brackets. No case folding is applied. -/
abbrev Declaration := String × String

/-- Table 2, ordered here only to present a finite list. -/
def standard : List Declaration :=
  [("owl",  "http://www.w3.org/2002/07/owl#"),
   ("rdf",  "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("xsd",  "http://www.w3.org/2001/XMLSchema#")]

/-- SPARQL [95] PN_CHARS_BASE. -/
def Base (c : Char) : Prop :=
  let n := c.toNat
  ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z') ∨
    (0x00C0 ≤ n ∧ n ≤ 0x00D6) ∨ (0x00D8 ≤ n ∧ n ≤ 0x00F6) ∨
    (0x00F8 ≤ n ∧ n ≤ 0x02FF) ∨ (0x0370 ≤ n ∧ n ≤ 0x037D) ∨
    (0x037F ≤ n ∧ n ≤ 0x1FFF) ∨ (0x200C ≤ n ∧ n ≤ 0x200D) ∨
    (0x2070 ≤ n ∧ n ≤ 0x218F) ∨ (0x2C00 ≤ n ∧ n ≤ 0x2FEF) ∨
    (0x3001 ≤ n ∧ n ≤ 0xD7FF) ∨ (0xF900 ≤ n ∧ n ≤ 0xFDCF) ∨
    (0xFDF0 ≤ n ∧ n ≤ 0xFFFD) ∨ (0x10000 ≤ n ∧ n ≤ 0xEFFFF)

instance (c : Char) : Decidable (Base c) := by unfold Base; infer_instance

/-- SPARQL [96] and [98] PN_CHARS. -/
def NameChar (c : Char) : Prop :=
  Base c ∨ c = '_' ∨ c = '-' ∨ ('0' ≤ c ∧ c ≤ '9') ∨ c.toNat = 0x00B7 ∨
  (0x0300 ≤ c.toNat ∧ c.toNat ≤ 0x036F) ∨ (0x203F ≤ c.toNat ∧ c.toNat ≤ 0x2040)

instance (c : Char) : Decidable (NameChar c) := by unfold NameChar; infer_instance

/-- The optional PN_PREFIX before the final colon of PNAME_NS. -/
def Stem : List Char → Prop
  | [] => True
  | c :: cs => Base c ∧ (∀ d ∈ cs, NameChar d ∨ d = '.') ∧ cs.getLast? ≠ some '.'

instance (cs : List Char) : Decidable (Stem cs) := by cases cs <;> unfold Stem <;> infer_instance

def Reserved (name : String) : Prop := name ∈ standard.map Prod.fst

def Coherent (ds : List Declaration) : Prop :=
  ds.Pairwise (fun a b => a.1 = b.1 → a.2 = b.2)

/-- After removing the delimiters, a declaration must supply a PNAME_NS
stem and an IRI in the sense of §2.4. -/
def Spelling (iri : String → Prop) (d : Declaration) : Prop :=
  Stem d.1.toList ∧ iri d.2

/-- §3.7 requires at most one declaration for any prefix name, and
forbids declaring the four names from Table 2. -/
def Valid (iri : String → Prop) (ds : List Declaration) : Prop :=
  (∀ d ∈ ds, Spelling iri d) ∧
    (ds.map Prod.fst).Nodup ∧ ∀ d ∈ ds, ¬ Reserved d.1

/-- The prefix relation provided by the document and Table 2. -/
def Binds (ds : List Declaration) (name ns : String) : Prop :=
  (name, ns) ∈ ds ∨ (name, ns) ∈ standard

/-- §3.7 expansion of an already decomposed abbreviated IRI. The
caller supplies its PNAME_LN decomposition. Validity of a prefix IRI
does not dispense with the validity check on the concatenation. -/
def Expands (iri : String → Prop) (ds : List Declaration)
    (name rest full : String) : Prop :=
  ∃ ns, Binds ds name ns ∧ full = ns ++ rest ∧ iri full

theorem Valid.coherent {iri : String → Prop} {ds : List Declaration}
    (h : Valid iri ds) : Coherent (ds ++ standard) := by
  obtain ⟨_, unique, fresh⟩ := h
  rw [Coherent, List.pairwise_append]
  refine ⟨?_, by decide, ?_⟩
  · change (ds.map Prod.fst).Pairwise (· ≠ ·) at unique
    rw [List.pairwise_map] at unique
    exact unique.imp fun ne eq => (ne eq).elim
  · intro a ha b hb eq
    exact (fresh a ha (List.mem_map.mpr ⟨b, hb, eq.symm⟩)).elim

private theorem same_namespace {ds : List Declaration} (ok : Coherent ds)
    {name x y : String} (a : (name, x) ∈ ds) (b : (name, y) ∈ ds) : x = y := by
  induction ds with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ok
    rcases List.mem_cons.mp a with rfl | ha
    · rcases List.mem_cons.mp b with eq | hb
      · exact (Prod.mk.inj eq).2.symm
      · exact first _ hb rfl
    · rcases List.mem_cons.mp b with rfl | hb
      · exact (first _ ha rfl).symm
      · exact ih rest ha hb

theorem Valid.binding_unique {iri : String → Prop} {ds : List Declaration}
    (h : Valid iri ds) {name x y : String} (a : Binds ds name x) (b : Binds ds name y) :
    x = y :=
  same_namespace h.coherent (List.mem_append.mpr a) (List.mem_append.mpr b)

theorem Valid.expansion_unique {iri : String → Prop} {ds : List Declaration}
    (h : Valid iri ds) {name rest x y : String}
    (a : Expands iri ds name rest x) (b : Expands iri ds name rest y) : x = y := by
  obtain ⟨_, ax, rfl, _⟩ := a
  obtain ⟨_, by', rfl, _⟩ := b
  rw [h.binding_unique ax by']

#print axioms Valid.binding_unique
#print axioms Valid.expansion_unique
#print axioms Valid.coherent

end L4Factoidal.OWL.FS.Prefix
