import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayDifference
import CombUnipotent.Annihilator.SeriesRayPositive

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The linear coefficient separates tied leading coordinates. -/
theorem ray_separated (a b : ι → ℝ) (i j : ι) (ha : a j ≤ a i) (hb : b j < b i) :
    Tendsto (fun t ↦ axisPath a b t i - axisPath a b t j) atTop atTop := by
  have h : (fun t : ℝ ↦ axisPath a b t i - axisPath a b t j) =
      (fun t : ℝ ↦ 2 * (t ^ 2 * (a i - a j) + t * (b i - b j))) := by
    funext t
    exact ray_difference a b i j t
  rw [h]
  exact ray_positive (a i - a j) (b i - b j) (sub_nonneg.mpr ha) (sub_pos.mpr hb)

end BMSZ.Counting.Continuation.AV.Packet
