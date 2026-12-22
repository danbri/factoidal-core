/-
Vocabulary for the example of OWL 2 RDF-Based Semantics (2012), §4.2.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
The example contains no literal names. Its datatype IRIs are still
present, as are all the RDF container membership properties.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004
import L4Factoidal.OWL.RdfBased.Model.Interpretation

namespace L4Factoidal.OWL.RdfBased.Model.Toy
open L4Factoidal.RDF Spec2004 VocabularyTables

def vocab : Vocabulary where
  iri u := rdfVocabulary u ∨ rdfsVocabulary u ∨ Names.owl u ∨ u ∈ datatypeNames ∨ u ∈ facetNames
  plain _ := False
  typed _ := False

theorem rdfNames (u : WfIri) (h : rdfVocabulary u) : vocab.iri u := .inl h
theorem schemaNames (u : WfIri) (h : rdfsVocabulary u) : vocab.iri u := .inr (.inl h)

theorem required : Names.required vocab.iri :=
  (Names.required_iff _).mpr fun _ h => .inr (.inr h)

theorem datatypeNames_in : ∀ u ∈ datatypeNames, vocab.iri u := required.2.1

private def base := "http://www.w3.org/".toByteArray.data.toList

-- Letters, decimal digits and the six characters # - . / : _
private def safe (c : UInt8) : Bool :=
  let n := c.toNat
  (97 ≤ n && n ≤ 122) || (65 ≤ n && n ≤ 90) || (45 ≤ n && n ≤ 58) ||
    n == 95 || n == 35

private def check (bs : List UInt8) : Bool :=
  (bs.take base.length == base) && bs.all safe && (bs.count 35 ≤ 1)

/-- A sufficient syntax condition restricted to the W3C host, an ASCII
path and an optional fragment. Only this subset is needed in the
example. This predicate does not implement RFC 3987 in general. -/
def absolute (u : WfIri) : Prop := check u.val.toByteArray.data.toList = true

private def accepted (u : WfIri) : Bool := check u.val.toByteArray.data.toList

private theorem checked_byte {b : UInt8} (h : safe b = true) :
    String.utf8EncodeChar (Char.ofNat b.toNat) = [b] ∧
    32 ≤ (Char.ofNat b.toNat).toNat ∧ (Char.ofNat b.toNat).toNat < 127 := by
  have finite : ∀ n : Fin 256, safe (UInt8.ofNat n.val) = true →
      String.utf8EncodeChar (Char.ofNat n.val) = [UInt8.ofNat n.val] ∧
      32 ≤ (Char.ofNat n.val).toNat ∧ (Char.ofNat n.val).toNat < 127 := by
    decide +kernel
  simpa only [UInt8.ofNat_toNat] using finite ⟨b.toNat,b.toNat_lt⟩ (by simpa using h)

private theorem ascii (bs : List UInt8) (h : bs.all safe = true) :
    (bs.map (fun b => Char.ofNat b.toNat)).utf8Encode = bs.toByteArray := by
  unfold List.utf8Encode
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hb,hbs⟩ := h
    simp only [List.map_cons,List.flatMap_cons,(checked_byte hb).1,List.singleton_append,
      List.toByteArray_inj]
    exact congrArg (b :: ·) (List.toByteArray_inj.mp (ih hbs))

private theorem no_controls {u : WfIri} (h : absolute u) :
    ∀ c ∈ u.val.toList, 0x20 ≤ c.toNat ∧ (c.toNat < 0x7f ∨ 0x9f < c.toNat) := by
  let bs := u.val.toByteArray.data.toList
  simp only [absolute,check,Bool.and_eq_true] at h
  have good : bs.all safe = true := h.1.2
  have eq : u.val = String.ofList (bs.map (fun b => Char.ofNat b.toNat)) := by
    rw [← String.toByteArray_inj,String.toByteArray_ofList,ascii bs good]
    exact ByteArray.ext (by simp [bs])
  rw [eq,String.toList_ofList]
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  have bounds := (checked_byte (List.all_eq_true.mp good b hb)).2
  exact ⟨bounds.1,.inl bounds.2⟩

private theorem decimal {n : String} (h : PositiveDecimal n.toList) :
    ∀ b ∈ n.toByteArray.data.toList, safe b = true ∧ b ≠ 35 := by
  rw [← String.utf8Encode_toList,List.utf8Encode,List.toList_data_toByteArray]
  intro b hb
  obtain ⟨c,hc,hit⟩ := List.mem_flatMap.mp hb
  obtain ⟨_,_,_,_,digits⟩ := h
  have hn : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := Char.isDigit_iff_toNat.mp (digits c hc)
  have one : c.utf8Size = 1 := by
    apply Char.utf8Size_eq_one_iff.mpr
    change c.val.toNat ≤ 127
    exact Nat.le_trans hn.2 (by decide)
  rw [String.utf8EncodeChar_eq_singleton one,List.mem_singleton] at hit
  subst b
  have range : 45 ≤ c.val.toUInt8.toNat ∧ c.val.toUInt8.toNat ≤ 58 := by
    change 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 at hn
    rw [UInt32.toNat_toUInt8,Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_,?_⟩
  · simp only [safe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact .inl (.inl (.inr range))
  · intro bad
    rw [bad] at range
    exact (by decide : ¬ (45 ≤ (35 : UInt8).toNat)) range.1

private theorem numbered (u : WfIri) (h : IsRdfMemberIri u) : absolute u := by
  obtain ⟨n,eq,digits⟩ := h
  let pre := (rdfNamespace ++ "_").toByteArray.data.toList
  let ds := n.toByteArray.data.toList
  have prefix_ok : pre.take base.length = base ∧ base.length ≤ pre.length ∧
      pre.all safe = true ∧ pre.count 35 = 1 := by decide +kernel
  have suffix_ok : ds.all safe = true := List.all_eq_true.mpr fun b hb => (decimal digits b hb).1
  have no_hash : ds.count 35 = 0 := List.count_eq_zero.mpr fun hd => (decimal digits 35 hd).2 rfl
  unfold absolute check
  rw [eq,rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,Array.toList_append]
  change (( ((pre ++ ds).take base.length == base) && (pre ++ ds).all safe) &&
    decide ((pre ++ ds).count 35 ≤ 1)) = true
  obtain ⟨first,len,all,hash⟩ := prefix_ok
  rw [List.take_append_of_le_length len,List.all_append,List.count_append,first,all,hash,
    suffix_ok,no_hash]
  simp

private theorem accepted_names {xs : List WfIri} (h : xs.all accepted = true)
    {u : WfIri} (mem : u ∈ xs) : absolute u := List.all_eq_true.mp h u mem

private theorem rdf_ok : Spec2004.rdfNames.all accepted = true := by decide +kernel
private theorem schema_ok : rdfsNames.all accepted = true := by decide +kernel
private theorem owl_ok : Names.owlNames.all accepted = true := by decide +kernel
private theorem data_ok : datatypeNames.all accepted = true := by decide +kernel
private theorem facets_ok : facetNames.all accepted = true := by decide +kernel

theorem absolute_of_mem (u : WfIri) (mem : vocab.iri u) : absolute u := by
  rcases mem with (hr|num)|hs|ho|hd|hf
  · exact accepted_names rdf_ok hr
  · exact numbered u num
  · exact accepted_names schema_ok hs
  · exact accepted_names owl_ok ho
  · exact accepted_names data_ok hd
  · exact accepted_names facets_ok hf

theorem reference (tags : String → Prop) (u : WfIri) (mem : vocab.iri u) :
    Syntax.Reference ⟨absolute,tags⟩ u :=
  ⟨no_controls (absolute_of_mem u mem),absolute_of_mem u mem⟩

theorem valid (tags : String → Prop) : vocab.Valid ⟨absolute,tags⟩ :=
  ⟨reference tags,fun _ h => False.elim h,fun _ h => False.elim h⟩

#print axioms required
#print axioms valid
end L4Factoidal.OWL.RdfBased.Model.Toy
