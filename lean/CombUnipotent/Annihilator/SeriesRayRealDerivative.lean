import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayLinearDerivative

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Differentiate the real exponential along an affine line. -/
theorem ray_real_derivative (a b : ℝ) (t : ℝ) : HasDerivAt (fun w : ℝ ↦ Real.exp (a + w * b)) (Real.exp (a + t * b) * b) t := by
  exact (ray_linear_derivative a b t).exp

end BMSZ.Counting.Continuation.AV.Packet
