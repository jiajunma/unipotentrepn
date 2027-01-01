import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRaySumLine

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- The first derivative as an identity of functions. -/
theorem ray_sum_line_function
    (i : ι)
    (S : Finset κ)
    (x : κ → ι → ℝ)
    (c : κ → ℂ)
    (u : ι → ℝ) :
    deriv (fun t ↦ rayExpSum S x c (rayShift i u t)) =
      (fun t ↦ rayExpSum S x (fun j ↦ c j * (x j i : ℂ)) (rayShift i u t)) := by
  funext t
  exact (ray_sum_line i S x c u t).deriv

end BMSZ.Counting.Continuation.AV.Packet
