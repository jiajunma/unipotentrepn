import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Subtracting the squared root applies the required factor to one coefficient. -/
theorem ray_step_value (p : ι × ℂ) (x : ι → ℝ) (c : ℂ) (u : ι → ℝ) :
    rayAtom x (c * (x p.1 : ℂ) ^ 2) u - p.2 ^ 2 * rayAtom x c u =
      rayAtom x (c * rayRootValue x p) u := by
  simp only [rayAtom, rayRootValue]
  ring

end BMSZ.Counting.Continuation.AV.Packet
