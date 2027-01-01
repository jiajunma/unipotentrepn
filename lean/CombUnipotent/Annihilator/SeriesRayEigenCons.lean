import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- The factor at the head of a differential product. -/
theorem ray_eigen_cons (p : ι × ℂ) (ps : List (ι × ℂ)) (x : ι → ℝ) :
    rayEigenvalue (p :: ps) x = rayRootValue x p * rayEigenvalue ps x := by
  simp only [rayEigenvalue, List.map_cons, List.prod_cons]

end BMSZ.Counting.Continuation.AV.Packet
