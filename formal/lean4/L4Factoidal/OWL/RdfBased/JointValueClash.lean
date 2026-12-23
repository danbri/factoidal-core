/-
OWL 2 Structural Specification §§4.1–4.3, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps
OWL 2 RDF-Based Semantics, Definition 4.1 and Table 3.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Datatype_Maps

Identity and range membership for three parts of the joint datatype
map. This relation uses the lexical spaces themselves. It does not
depend on a reader or a choice of RDF graph serialisation.
-/
import L4Factoidal.OWL.RdfBased.JointRange

namespace L4Factoidal.OWL.RdfBased.JointValueClash
open L4Factoidal.RDF Spec2004 DS JointDatatypes
open Struct.DL.DatatypeVocabulary (RealFamily)
open Numeric.RealValue (ofRat ofRat_eq)

/-- The values denoted by real-family, floating and xsd:string literals.
Real-family literals denote rationals even though owl:real is wider.
Float and double have separate value spaces. -/
inductive Value where
  | rational (q : Rat)
  | floating (f : Floating.Format) (x : Floating.Value)
  | text (s : String)
  deriving DecidableEq

/-- A partial lexical mapping on RDF 2004 typed literals. -/
inductive Denotes (t : Typed) : Value → Prop where
  | rational {q} : Numeric.lexical t.datatype t.text = some q → Denotes t (.rational q)
  | floating {f : Floating.Format} {x} : t.datatype = f.iri →
      Floating.reference.lexical f t.text = some x → Denotes t (.floating f x)
  | text : t.datatype = xsdString → Strings.Text t.text → Denotes t (.text t.text)

variable (o : Options) {a b : Typed} {x y : Value} {u : WfIri}

def image : Value → Domain o
  | .rational q => Assembly.Input.embed o.xml (real (ofRat q))
  | .floating f v => Assembly.Input.embed o.xml (float f v)
  | .text s => Assembly.Input.embed o.xml (encode (.text s))

/-- Lexical correspondence.
Says: every denotation gives the same value in each joint map.
Does not say: all OWL datatypes have a denotation in this fragment. -/
theorem lexical (h : Denotes a x) :
    (direct o).lexical a.datatype a.text = some (image o x) := by
  cases h with
  | rational h =>
    have ht := Numeric.space_name (Numeric.lexical_mem h)
    have laws := numeric o
    rw [(laws.agreement _ (laws.name ht) ht).2.1]
    simp only [Numeric.fragment,h,Option.map_some]
    rfl
  | @floating f v ht hv =>
    have laws := floating o
    rw [ht,(laws.agreement _ (laws.name f) ⟨_,Floating.format_iri f⟩).2.1]
    simp only [Floating.fragment,Floating.format_iri,Option.bind_some,hv,Option.map_some]
    rfl
  | text ht hs =>
    rw [ht]
    exact ((strings o).lift (inclusion o)).value_string hs

/-- Identity law.
Says: a pair of lexical values has one image exactly when the values
are identical, including the floating format and sign of zero.
Does not say: all distinct values compare unequal under XSD facets. -/
theorem image_eq : image o x = image o y ↔ x = y := by
  refine ⟨?_, congrArg (image o)⟩
  intro h
  cases x <;> cases y <;> simp only [image] at h
  all_goals
    have eq := (inclusion o).injective h
    simp only [real,float,encode,Floating.real,Floating.encode,Primitive.number,
      Primitive.text,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
      Strings.Value.text.injEq,ofRat_eq,reduceCtorEq] at eq
  all_goals simpa only [Value.rational.injEq,Value.text.injEq,Value.floating.injEq] using eq

/-- Value identity.
Says: two admitted typed literals have equal mapped values exactly
when their denotations coincide, including across numeric types.
Does not say: equality of two undefined readings identifies a value. -/
theorem identity_iff (ha : Denotes a x) (hb : Denotes b y) :
    (direct o).lexical a.datatype a.text = (direct o).lexical b.datatype b.text ↔ x = y := by
  rw [lexical o ha,lexical o hb,Option.some.injEq,image_eq]

/-- Value-space law.
Says: a floating or text value is outside every real-family range.
Does not say: its lexical spelling is invalid as an integer. -/
theorem outside_real (hu : RealFamily u.val) (other : ∀ q, x ≠ .rational q) :
    ¬ (direct o).space u (image o x) := by
  intro mem
  obtain ⟨z,_,h⟩ := ((numeric o).space_iff hu _).mp mem
  cases x with
  | rational q => exact other q rfl
  | floating => nomatch h
  | text => nomatch h

/-- Integer-space law.
Says: a rational value must be integral and within the datatype bounds.
Does not say: the original lexical form must use integer syntax. -/
theorem integer_iff {q : Rat} (hu : Numeric.integerType u) :
    (direct o).space u (image o (.rational q)) ↔
      q = (q.num : Rat) ∧ Numeric.inBounds u q.num := by
  have laws := numeric o
  constructor
  · intro mem
    obtain ⟨z,hz,eq⟩ := (laws.space_iff (JointRange.integer_real hu) _).mp mem
    have same : z = ofRat q := laws.injective eq
    obtain ⟨n,hn,eq'⟩ := (Numeric.space_integer hu z).mp hz
    rw [ofRat_eq.mp (same.symm.trans eq'),Rat.num_intCast]
    exact ⟨rfl,hn⟩
  · rintro ⟨eq,hn⟩
    have mem : Numeric.space u (ofRat q) := by
      rw [eq]
      exact (Numeric.integer_space_iff hu _).mpr hn
    exact laws.mem mem

#print axioms lexical
#print axioms image_eq
#print axioms identity_iff
#print axioms outside_real
#print axioms integer_iff
end L4Factoidal.OWL.RdfBased.JointValueClash
