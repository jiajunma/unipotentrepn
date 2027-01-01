import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayDistance
import CombUnipotent.Annihilator.SeriesRayIdentity

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- Equal quadratic norms force a strict loss off the chosen exponent. -/
theorem ray_gap
    (a x : ι → ℝ)
    (he : (∑ i, (x i) ^ 2) = (∑ i, (a i) ^ 2))
    (hne : x ≠ a) :
    (∑ i, (x i - a i) * a i) < 0 := by
  have hid := ray_identity a x
  have hdist := ray_distance a x hne
  rw [he] at hid
  linarith

end BMSZ.Counting.Continuation.AV.Packet
