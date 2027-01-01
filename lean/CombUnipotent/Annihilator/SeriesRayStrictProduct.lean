import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayFollowing
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- The strict pair product equals nested upper interval products. -/
theorem ray_strict_product (f : Fin n × Fin n → ℝ) :
    (∏ p ∈ rayPairs n, f p) = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f (i, j) := by
  classical
  unfold rayPairs
  rw [Finset.prod_filter]
  change (∏ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ,
      if p.1 < p.2 then f p else 1) = _
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [← Finset.prod_filter, ray_following]

end BMSZ.Counting.Continuation.AV.Packet
