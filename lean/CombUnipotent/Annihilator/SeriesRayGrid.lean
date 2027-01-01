import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- Sum over all strict pairs by first coordinate. -/
theorem ray_grid
    (f : Fin n × Fin n → ℝ) :
    (∑ p ∈ rayPairs n, f p) = (∑ i : Fin n, (∑ j : Fin n, if i < j then f (i,j) else 0)) := by
  unfold rayPairs
  rw [Finset.sum_filter]
  exact Finset.sum_product (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
    (fun p : Fin n × Fin n ↦ if p.1 < p.2 then f p else 0)

end BMSZ.Counting.Continuation.AV.Packet
