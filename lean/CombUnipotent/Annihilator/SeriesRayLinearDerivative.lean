import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Derivative of an affine phase in one real variable. -/
theorem ray_linear_derivative (a b : ℝ) (t : ℝ) : HasDerivAt (fun w : ℝ ↦ a + w * b) b t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const b).const_add a

end BMSZ.Counting.Continuation.AV.Packet
