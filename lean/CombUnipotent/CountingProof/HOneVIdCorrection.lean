import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVEmpty

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity correction is zero. -/
theorem correction_one (cs : CoxeterSystem M W) (i : B) (f : Regular W) (F : W → Regular W) : correction cs i 1 f F = 0 := by
  unfold correction
  rw [descentSet_one cs, Finset.sum_empty]

end BMSZ.Counting.Hecke
