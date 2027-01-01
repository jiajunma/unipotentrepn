import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- The empty differential product acts by the identity. -/
theorem ray_eigen_nil (x : ι → ℝ) : rayEigenvalue [] x = 1 := by
  simp only [rayEigenvalue, List.map_nil, List.prod_nil]

end BMSZ.Counting.Continuation.AV.Packet
