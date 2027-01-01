import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayComplexDerivative

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Differentiate the exponential without changing its constant coefficient. -/
theorem ray_weighted_derivative (a b : ℝ) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℝ ↦ c * ((Real.exp (a + w * b) : ℝ) : ℂ))
      ((c * (b : ℂ)) * ((Real.exp (a + t * b) : ℝ) : ℂ)) t := by
  convert (ray_complex_derivative a b t).const_mul c using 1 <;> ring

end BMSZ.Counting.Continuation.AV.Packet
