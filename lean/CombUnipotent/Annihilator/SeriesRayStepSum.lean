import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRaySecondLine
import CombUnipotent.Annihilator.SeriesRayStepValue

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- A single even factor acts on the entire finite exponential sum. -/
theorem ray_step_sum
    (p : ι × ℂ)
    (S : Finset κ)
    (x : κ → ι → ℝ)
    (c : κ → ℂ) :
    rayStep p (rayExpSum S x c) = rayExpSum S x (fun j ↦ c j * rayRootValue (x j) p) := by
  funext u
  unfold rayStep
  rw [ray_second_line p.1 S x c u]
  unfold rayExpSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ ray_step_value p (x j) (c j) u

end BMSZ.Counting.Continuation.AV.Packet
