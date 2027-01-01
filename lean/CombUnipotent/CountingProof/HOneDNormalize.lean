import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDShiftSum
import CombUnipotent.CountingProof.HOneDTwo
import CombUnipotent.CountingProof.HOneDSquare

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The signed inverse over the Laurent ring. -/
theorem canonical_dual_identity [Fintype W] {b : W} (hb : cs.IsLongest b) (y u : W) : (∑ x : W, lengthSign cs u * lengthSign cs x * canonical cs y x * canonical cs (b * u) (b * x)) = if y = u then (1 : Scalars) else 0 := by
  have h := congrArg (fun p : Scalars => lengthSign cs (b * u) * p)
    (inversion_translated cs hb y u)
  rw [Finset.mul_sum] at h
  simpa only [← mul_assoc, lengthSign_translate cs hb, mul_ite, mul_zero,
    lengthSign_square] using h

end BMSZ.Counting.Hecke
