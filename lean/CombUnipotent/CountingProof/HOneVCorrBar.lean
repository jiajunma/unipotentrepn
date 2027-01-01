import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVBSum
import CombUnipotent.CountingProof.HOneVInteger

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar fixes the correction sum. -/
theorem correction_bar (i : B) (x : W) (f : Regular W) (F : W → Regular W) (hF : ∀ z ∈ descentSet cs i x, IsColumn cs z (F z)) : bar cs (correction cs i x f F) = correction cs i x f F := by
  unfold correction
  rw [bar_finite cs]
  apply Finset.sum_congr rfl
  intro z hz
  rw [bar_zsmul cs, (hF z hz).1]

end BMSZ.Counting.Hecke
