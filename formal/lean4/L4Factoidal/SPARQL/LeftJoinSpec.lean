/-
SPARQL Query, multiset definitions of Filter, Diff and LeftJoin.
https://www.w3.org/TR/2008/REC-rdf-sparql-query-20080115/#defn_algDiff
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algDiff
https://www.w3.org/2013/sparql-errata#errata-query-7a
https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#defn_algDiff

Use the composition with Diff. The errata address the explanatory
expansion in the 1.1 text. The working draft changes Diff itself.
-/
import L4Factoidal.SPARQL.BagSpec

namespace L4Factoidal.SPARQL.BagSpec

/-- Texts of the Diff clause only. In particular the 2008 case
compares the algebra formula on given mappings with shared term
identity. It does not convert 2004 plain literals to typed literals. -/
inductive DiffText where
  | rec10  -- Recommendation, 15 January 2008
  | rec11  -- Recommendation, 21 March 2013
  | wd12   -- Working Draft, 22 December 2026

/-- At fixed dataset, active graph and expression context, supply
the effective Boolean value on each mapping. An expression error
or an undefined EBV gives none. This presumes a fixed outcome for
each mapping, as required by the multiset formulation. -/
abbrev Condition := Mapping → Option Bool

/-- An outcome on a compatible merge that permits keeping the left
mapping in Diff. Both Recommendations explicitly require EBV false. -/
def DiffText.rejects (ed : DiffText) (b : Option Bool) : Prop :=
  match ed with
  | .rec10 | .rec11 => b = some false
  | .wd12 => b ≠ some true

/-- Incompatible mappings admit no merge. Each compatible pair
has exactly one merge, so the universal test includes precisely
the compatible right mappings with positive multiplicity. -/
def Retained (ed : DiffText) (f : Condition) (b : Bag) (x : Mapping) : Prop :=
  ∀ y, 0 < b.card y → ∀ z, Merge x y z → ed.rejects (f z)

/-- Only EBV true survives Filter. -/
def Filter (f : Condition) (a result : Bag) : Prop :=
  ∀ x, result.card x = if f x = some true then a.card x else 0

/-- The cardinality contributed by Diff is either the entire left
multiplicity or zero. No disjoint-domain exception as in MINUS. -/
def Diff (ed : DiffText) (f : Condition) (a b result : Bag) : Prop :=
  ∀ x, (Retained ed f b x → result.card x = a.card x) ∧
    (¬ Retained ed f b x → result.card x = 0)

/-- LeftJoin = Filter(expr, Join) ∪ Diff, using multiset union. -/
def LeftJoin (ed : DiffText) (f : Condition) (a b result : Bag) : Prop :=
  ∃ j k d, Join a b j ∧ Filter f j k ∧ Diff ed f a b d ∧ Union k d result

/-- The 2008 and 2013 compositional formulas agree on the same bags
and the same EBV outcomes. This does not compare the source languages
or impose any translation between their RDF alphabets. -/
theorem LeftJoin.rec10_iff_rec11 (f : Condition) (a b result : Bag) :
    LeftJoin .rec10 f a b result ↔ LeftJoin .rec11 f a b result := Iff.rfl

#print axioms LeftJoin.rec10_iff_rec11
end L4Factoidal.SPARQL.BagSpec
