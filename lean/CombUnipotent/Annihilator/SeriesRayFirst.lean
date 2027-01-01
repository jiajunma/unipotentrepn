import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayGrid
import CombUnipotent.Annihilator.SeriesRayUpper
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- Each first coordinate occurs once per following position. -/
theorem ray_first (u : Fin n → ℝ) :
    (∑ p ∈ rayPairs n, u p.1) = ∑ i : Fin n, (((Finset.Ioi i).card : ℝ) * u i) := by
  rw [ray_grid (fun p : Fin n × Fin n ↦ u p.1)]
  apply Finset.sum_congr rfl
  intro i _
  simpa using ray_upper i (u i)

end BMSZ.Counting.Continuation.AV.Packet
