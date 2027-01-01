import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayRealDerivative

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- The same exponential in a complex-valued trace. -/
theorem ray_complex_derivative (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun w : ℝ ↦ ((Real.exp (a + w * b) : ℝ) : ℂ))
      (((Real.exp (a + t * b) : ℝ) : ℂ) * (b : ℂ)) t := by
  simpa only [Complex.ofReal_mul] using (ray_real_derivative a b t).ofReal_comp

end BMSZ.Counting.Continuation.AV.Packet
