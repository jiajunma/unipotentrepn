import CombUnipotent.CountingProof.HOneRiseImage
import CombUnipotent.CountingProof.HOneLFamily
import CombUnipotent.CountingProof.HeckeDescents

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {L L' : Type}

/-- The same target cell has the complementary collection and the complete signed family. -/
theorem dual_collection_and_family [Fintype W] [Fintype W'] [Fintype L] [Fintype L'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) : (dualIndices f '' ascentCollection cs' hb' (e (b * o)) = ascentCollection cs hb o) ∧ (∃ E : {i : L // S.mult (rightCell (simpleBasis cs hb) o) i ≠ 0} ≃ {j : L' // T.mult (rightCell (simpleBasis cs' hb') (e (b * o))) j ≠ 0}, ∀ i, (E i).val = twistLabel e (lengthCharacter cs) S T i.val) := by
  exact ⟨dual_collection_image cs cs' e f hs hb hb' o, signed_family_equiv cs cs' e f hs S T hb hb' o⟩

end BMSZ.Counting.Hecke
