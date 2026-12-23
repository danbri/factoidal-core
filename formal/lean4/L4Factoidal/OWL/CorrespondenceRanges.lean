/-
OWL 2 Direct Semantics (2012), §2.2.2, Table 3.
OWL 2 RDF-Based Semantics (2012), Tables 5.4, 5.5 and 5.7.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Compare unary data ranges on the image of the Direct data domain.
The same embedding interprets the entries of enumerations and the
arguments of constraining facets throughout a derivation.
-/
import L4Factoidal.OWL.CorrespondenceRoles
import L4Factoidal.OWL.DirectExpressionLaws

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL

/-- The image is contained in LV. It need not exhaust LV. -/
structure ValueEmbedding (Data : Type) (i : RDF.Interp) where
  val : Data → i.idom
  inj : ∀ x y, val x = val y → x = y
  literal : ∀ x, icext i (val x) (i.iIri RDFS.rdfsLiteral)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data) (i : RDF.Interp) (d : ValueEmbedding Data i)
    (params : Parameters i)

/-- A restriction selects one sequence of nodes and one property and
value at each position. The property guard is IP as printed in Table 5.7.
Its extension equation follows from the semantic table. Only the base
datatype and the individual facet interpretations require agreement. -/
inductive RangeAligned : DataRange → i.idom → Prop where
  | structural {z : i.idom} {a b : DataRange}
      (same : Structural.rangeId a = Structural.rangeId b) (part : RangeAligned a z) :
      RangeAligned b z
  | named (u : WfIri) (agree : ∀ y, I.datatype u y ↔ icext i (d.val y) (i.iIri u)) :
      RangeAligned (.datatype u) (i.iIri u)
  | inter {z s : i.idom} (xs : List (DataRange × i.idom))
      (edge : i.iext (i.iIri owlIntersectionOf) z s)
      (seq : SeqIs i s (xs.map Prod.snd))
      (parts : ∀ a ∈ xs, RangeAligned a.1 a.2) :
      RangeAligned (.intersection (xs.map Prod.fst)) z
  | union {z s : i.idom} (xs : List (DataRange × i.idom))
      (edge : i.iext (i.iIri owlUnionOf) z s)
      (seq : SeqIs i s (xs.map Prod.snd))
      (parts : ∀ a ∈ xs, RangeAligned a.1 a.2) :
      RangeAligned (.union (xs.map Prod.fst)) z
  | complement {z f : i.idom} {r : DataRange}
      (edge : i.iext (i.iIri VocabularyTables.owlDatatypeComplementOf) z f)
      (part : RangeAligned r f) :
      RangeAligned (.complement r) z
  | one {z s : i.idom} (ls : List WfLiteral)
      (edge : i.iext (i.iIri owlOneOf) z s) (seq : SeqIs i s (ls.map (d.val ∘ I.literal))) :
      RangeAligned (.oneOf ls) z
  | restriction {z s : i.idom} (dt : WfIri) (nodes : List i.idom)
      (fs : Fin nodes.length → WfIri × WfLiteral)
      (onD : i.iext (i.iIri VocabularyTables.owlOnDatatype) z (i.iIri dt))
      (withR : i.iext (i.iIri VocabularyTables.owlWithRestrictions) z s)
      (seq : SeqIs i s nodes)
      (prop : ∀ j, icext i (i.iIri (fs j).1) (i.iIri RDFS.rdfProperty))
      (edges : ∀ j, i.iext (i.iIri (fs j).1) (nodes.get j) (d.val (I.literal (fs j).2)))
      (base : ∀ y, I.datatype dt y ↔ icext i (d.val y) (i.iIri dt))
      (agree : ∀ j y, I.facet dt (fs j).1 (fs j).2 y ↔
        params.facets.IF2V (i.iIri dt) (i.iIri (fs j).1) (d.val (I.literal (fs j).2)) (d.val y)) :
      RangeAligned (.restriction dt (List.ofFn fs)) z

/-- The top datatype agrees at all embedded values. -/
theorem RangeAligned.literal :
    RangeAligned I i d params (.datatype DS.rdfsLiteral) (i.iIri RDFS.rdfsLiteral) :=
  .named DS.rdfsLiteral fun y => iff_of_true (I.literalTop y) (d.literal y)

variable {I i d params}

/-- Local denotation theorem.
Says: An aligned data range has the Direct extension at every embedded
value. For a restriction, a single reading suffices since the table
holds for every simultaneous choice of facet edges.
Does not say: There is an interpretation realising those edges, the
readings are unique or every RDF literal value lies in the image. -/
theorem RangeAligned.extension {r : DataRange} {z : i.idom}
    (a : RangeAligned I i d params r z) (h : SemanticTables i params) (y : Data) :
    I.range r y ↔ icext i (d.val y) z := by
  induction a with
  | structural same part ih => rw [← I.range_congr same]; exact ih
  | named u agree => rw [DS.Interpretation.range]; exact agree y
  | inter xs edge seq parts ih =>
    rw [DS.Interpretation.range,((h.boolean.intersectionOf _ _ _ seq).mp edge).2.2]
    constructor
    · intro all u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact (ih p hp).mp (all _ (List.mem_map_of_mem hp))
    · intro all u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact (ih p hp).mpr (all _ (List.mem_map_of_mem hp))
  | union xs edge seq parts ih =>
    rw [DS.Interpretation.range,((h.boolean.unionOf _ _ _ seq).mp edge).2.2]
    constructor
    · rintro ⟨u,hu,mem⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact ⟨_,List.mem_map_of_mem hp,(ih p hp).mp mem⟩
    · rintro ⟨u,hu,mem⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact ⟨_,List.mem_map_of_mem hp,(ih p hp).mpr mem⟩
  | complement edge part ih =>
    rw [DS.Interpretation.range,h.boolean.datatypeComplementOf _ _ edge,and_iff_right (d.literal y)]
    exact not_congr ih
  | one ls edge seq =>
    rw [DS.Interpretation.range,((h.boolean.oneOf _ _ _ seq).mp edge).2,List.mem_map]
    exact exists_congr fun l => and_congr_right fun _ => ⟨congrArg d.val,d.inj _ _⟩
  | restriction dt nodes fs onD withR seq prop edges base agree =>
    have ext := (h.facets _ _ _ nodes seq onD withR (fun j => i.iIri (fs j).1)
      (fun j => d.val (I.literal (fs j).2)) prop edges).2 (d.val y)
    rw [DS.Interpretation.range,ext]
    refine and_congr (base y) ⟨?_,?_⟩
    · exact fun all j => (agree j y).mp (all _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    · intro all p hp
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      exact (agree j y).mpr (all j)

#print axioms RangeAligned.literal
#print axioms RangeAligned.extension
end L4Factoidal.OWL.Correspondence
