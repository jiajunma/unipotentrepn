import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayComplexRest
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The limiting coefficient on a fixed ordered assignment includes its inducing sign. -/
theorem ray_weighted (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (s : ι → Bool)
    (a b : ι → ℝ) (h : rayOrder k e δ a b)
    (c : ℂ) (A : Finset ι) :
    Tendsto (fun t ↦ (c * cubeWord A s) *
      ((rayRemainder k e δ s (axisPath a b t) : ℝ) : ℂ))
      atTop (𝓝 (c * cubeWord A s)) := by
  simpa using (ray_complex_rest k e δ s a b h).const_mul (c * cubeWord A s)

end BMSZ.Counting.Continuation.AV.Packet
