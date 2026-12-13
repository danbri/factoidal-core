/-
Property path syntax shared by the SHACL decoder and the mathematical
semantics. PathSpec gives meaning to an already decoded path.
https://www.w3.org/TR/2017/REC-shacl-20170720/#property-paths
-/
import L4Factoidal.RDF.Terms

namespace L4Factoidal.SHACL
open L4Factoidal.RDF

/-- A SHACL property path: the seven syntactic forms of §2.3.1
(predicate, inverse, sequence, alternative, zero-or-more, one-or-more,
zero-or-one). -/
inductive Path where
  | pred (p : WfIri)
  | inverse (p : Path)
  | seq (ps : List Path)
  | alt (ps : List Path)
  | zeroOrMore (p : Path)
  | oneOrMore (p : Path)
  | zeroOrOne (p : Path)
  deriving Repr, Inhabited

end L4Factoidal.SHACL
