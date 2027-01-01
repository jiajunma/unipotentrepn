import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayRemainder
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The correction converges to one in the coefficient field. -/
theorem ray_complex_rest (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (s : ι → Bool)
    (a b : ι → ℝ)
    (h : rayOrder k e δ a b) :
    Tendsto (fun t ↦ ((rayRemainder k e δ s (axisPath a b t) : ℝ) : ℂ)) atTop (𝓝 1) := by
  have hC : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 1) (𝓝 ((1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  simpa only [Function.comp_def, Complex.ofReal_one] using
    hC.comp (ray_remainder k e δ s a b h)

end BMSZ.Counting.Continuation.AV.Packet
