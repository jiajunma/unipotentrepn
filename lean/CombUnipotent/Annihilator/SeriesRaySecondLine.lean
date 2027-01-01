import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRaySumLineFunction
import CombUnipotent.Annihilator.SeriesRaySumLine
import CombUnipotent.Annihilator.SeriesRayShiftZero

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- The second derivative multiplies each coefficient by the squared frequency. -/
theorem ray_second_line
    (i : ι)
    (S : Finset κ)
    (x : κ → ι → ℝ)
    (c : κ → ℂ)
    (u : ι → ℝ) :
    deriv (deriv (fun t ↦ rayExpSum S x c (rayShift i u t))) 0 = rayExpSum S x (fun j ↦ c j * (x j i : ℂ) ^ 2) u := by
  rw [ray_sum_line_function i S x c u]
  rw [(ray_sum_line i S x (fun j ↦ c j * (x j i : ℂ)) u 0).deriv]
  rw [ray_shift_zero]
  simp only [mul_assoc, pow_two]

end BMSZ.Counting.Continuation.AV.Packet
