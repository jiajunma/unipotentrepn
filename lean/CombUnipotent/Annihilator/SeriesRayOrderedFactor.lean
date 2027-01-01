import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayGeometric
import CombUnipotent.Annihilator.SeriesRayOrient
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- An oriented Vandermonde factor with its denominator. -/
theorem ray_ordered_factor (s r : Bool) (u v : ℝ) (h : v ≤ u) :
    rayFactor s r u v =
      ((-raySign s) * (raySign r * Real.exp v - raySign s * Real.exp u)) /
        Real.exp ((u + v) / 2) := by
  unfold rayFactor
  rw [ray_geometric s r u v, ray_orient s r u v h]

end BMSZ.Counting.Continuation.AV.Packet
