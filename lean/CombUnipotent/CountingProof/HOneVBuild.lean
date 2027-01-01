import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVDiff
import CombUnipotent.CountingProof.HOneVShiftBar
import CombUnipotent.CountingProof.HOneVCorrBar
import CombUnipotent.CountingProof.HOneVShiftTop
import CombUnipotent.CountingProof.HOneVCorrTop
import CombUnipotent.CountingProof.HOneVShiftSupport
import CombUnipotent.CountingProof.HOneVCorrSupport
import CombUnipotent.CountingProof.HOneVAscent
import CombUnipotent.CountingProof.HOneVCancel

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A column one step higher. -/
theorem column_ascent (i : B) {x : W} {f : Regular W}
    (hf : IsColumn cs x f) (hx : cs.length x < cs.length (cs.simple i * x))
    (F : W → Regular W) (hF : ∀ z ∈ descentSet cs i x, IsColumn cs z (F z)) :
    IsColumn cs (cs.simple i * x) (shifted cs i f - correction cs i x f F) := by
  unfold IsColumn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bar_sub cs, bar_shifted cs i, hf.1, correction_bar cs i x f F hF]
  · rw [Finsupp.sub_apply, shifted_diagonal cs i hf hx,
      correction_diagonal cs i x f F hF hx, sub_zero]
  · intro z hz
    have hzx : ¬ BruhatLE cs z x := by
      intro hzx'
      exact hz (bruhat_trans cs hzx' (simple_ascent_bruhat cs i hx))
    rw [Finsupp.sub_apply, shifted_support cs i hf hx z hz,
      correction_support cs i x f F hF z hzx, sub_zero]
  · intro z hz
    exact correction_cancels cs i x f F hF hf hx z hz

end BMSZ.Counting.Hecke
