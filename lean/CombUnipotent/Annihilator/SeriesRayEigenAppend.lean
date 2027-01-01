import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Concatenating the coordinate tests multiplies their eigenvalues. -/
theorem ray_eigen_append (ps : List (ι × ℂ)) (qs : List (ι × ℂ)) (x : ι → ℝ) :
    rayEigenvalue (ps ++ qs) x = rayEigenvalue ps x * rayEigenvalue qs x := by
  simp only [rayEigenvalue, List.map_append, List.prod_append]

end BMSZ.Counting.Continuation.AV.Packet
