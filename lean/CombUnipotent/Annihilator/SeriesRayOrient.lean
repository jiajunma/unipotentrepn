import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySignPositive
import CombUnipotent.Annihilator.SeriesRaySignNegative
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- Absolute differences with the determinant orientation. -/
theorem ray_orient (s r : Bool) (u v : ℝ) (h : v ≤ u) :
    abs (raySign s * Real.exp u - raySign r * Real.exp v) =
      (-raySign s) * (raySign r * Real.exp v - raySign s * Real.exp u) := by
  have hexp : Real.exp v ≤ Real.exp u := Real.exp_le_exp.mpr h
  cases s with
  | false =>
      have hA : raySign r * Real.exp v ≤ Real.exp u :=
        le_trans (ray_sign_positive r v) hexp
      convert abs_of_nonneg (sub_nonneg.mpr hA) using 1 <;>
        simp [raySign] <;> ring
  | true =>
      have hA : -Real.exp u ≤ raySign r * Real.exp v :=
        le_trans (neg_le_neg hexp) (ray_sign_negative r v)
      convert abs_of_nonpos (sub_nonpos.mpr hA) using 1 <;>
        simp [raySign] <;> ring

end BMSZ.Counting.Continuation.AV.Packet
