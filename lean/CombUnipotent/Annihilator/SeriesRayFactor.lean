import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayNumerator
import CombUnipotent.Annihilator.SeriesRayGeometric
import CombUnipotent.Annihilator.SeriesRayMean
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The exact two-axis factor in the chosen order. -/
theorem ray_factor
    (s r : Bool) (u v : ℝ) :
    rayFactor s r u v = Real.exp ((u - v) / 2) * rayCorrection s r u v := by
  unfold rayFactor
  rw [ray_numerator, ray_geometric]
  rw [← ray_mean u v]
  ring

end BMSZ.Counting.Continuation.AV.Packet
