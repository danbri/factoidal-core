/-
Decision procedures for the bounded subtag productions. The independent
grammar in Bcp47 has no dependency on the recogniser.
-/
import L4Factoidal.RDF.Bcp47

namespace L4Factoidal.RDF.Bcp47

instance (c : Char) : Decidable (alpha c) := by unfold alpha; infer_instance
instance (c : Char) : Decidable (digit c) := by unfold digit; infer_instance
instance (c : Char) : Decidable (alnum c) := by unfold alnum; infer_instance

instance (P : Char → Prop) [DecidablePred P] (lo hi : Nat) (w : Subtag) :
    Decidable (token P lo hi w) := by unfold token; infer_instance

instance (w : Subtag) : Decidable (region w) := by unfold region; infer_instance
instance (w : Subtag) : Decidable (variant w) := by unfold variant; infer_instance

instance (s : String) : Decidable (spelling s) := by unfold spelling; infer_instance

end L4Factoidal.RDF.Bcp47
