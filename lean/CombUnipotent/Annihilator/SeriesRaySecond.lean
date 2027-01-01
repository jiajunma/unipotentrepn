import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayGrid
import CombUnipotent.Annihilator.SeriesRayLower
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- Each second coordinate occurs once per preceding position. -/
theorem ray_second (u : Fin n → ℝ) : (∑ p ∈ rayPairs n, u p.2) = (∑ i : Fin n, (((Finset.Iio i).card : ℝ) * u i)) := by
  rw [ray_grid (fun p : Fin n × Fin n ↦ u p.2), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ ray_lower i (u i)

end BMSZ.Counting.Continuation.AV.Packet
