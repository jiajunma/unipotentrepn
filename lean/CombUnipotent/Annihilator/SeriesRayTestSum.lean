import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayStepsSum
import CombUnipotent.Annihilator.SeriesRayTotalSymbol

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Exact differential test on a finite sum of exponential terms. -/
theorem ray_test_sum
    (ls : List ℂ)
    (S : Finset κ)
    (x : κ → ι → ℝ)
    (c : κ → ℂ) :
    rayTest ls (rayExpSum S x c) = rayExpSum S x (fun j ↦ c j * raySymbolProduct ls (x j)) := by
  unfold rayTest
  rw [ray_steps_sum]
  simp only [ray_total_symbol]

end BMSZ.Counting.Continuation.AV.Packet
