import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayEqual
import CombUnipotent.Annihilator.SeriesRayVanish

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The normalized exponential retains exactly the selected exponent. -/
theorem ray_select
    (a b x : ι → ℝ)
    (he : (∑ i, (x i) ^ 2) = (∑ i, (a i) ^ 2)) :
    Tendsto (axisRatio a b x) atTop (𝓝 (if x = a then 1 else 0)) := by
  by_cases h : x = a
  · subst x
    rw [if_pos rfl]
    have hr : axisRatio a b a = fun _ : ℝ => 1 := by
      funext t
      exact ray_equal a b t
    rw [hr]
    exact tendsto_const_nhds
  · rw [if_neg h]
    exact ray_vanish a b x he h

end BMSZ.Counting.Continuation.AV.Packet
