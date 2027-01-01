import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- The eigenvalue for all parameters on one axis. -/
theorem ray_axis_symbol (ls : List ℂ) (i : ι) (x : ι → ℝ) :
    rayEigenvalue (rayAxisTests ls i) x = raySymbol ls (x i) := by
  simp only [rayEigenvalue, rayAxisTests, raySymbol, List.map_map, rayRootValue]
  rfl

end BMSZ.Counting.Continuation.AV.Packet
