import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySmall
import CombUnipotent.Annihilator.SeriesRayPairBit
import CombUnipotent.Annihilator.SeriesRayPlacement
import CombUnipotent.Annihilator.SeriesRayMarks

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The normalized factor is nonnegative on the closed chamber. -/
theorem ray_reduced_nonneg (s r : Bool) (u v : ℝ) (h : v ≤ u) : 0 ≤ 1 - raySign s * raySign r * Real.exp (v - u) := by
  rcases ray_pair_bit s r with hbit | hbit
  · rw [hbit]
    have hsmall := ray_small u v h
    linarith
  · rw [hbit]
    have hpos := Real.exp_pos (v - u)
    linarith

end BMSZ.Counting.Continuation.AV.Packet
