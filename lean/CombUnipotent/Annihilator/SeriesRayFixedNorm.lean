import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPermuted
import CombUnipotent.Annihilator.SeriesRaySquareEntry
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- All assignments have the same squared norm. -/
theorem ray_fixed_norm
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) :
    (∑ i, (rayExponent k e δ i) ^ 2) = ∑ p : raySlots k, (rayHeight k p : ℝ) ^ 2 := by
  calc
    (∑ i, (rayExponent k e δ i) ^ 2) =
        ∑ i, (rayHeight k (e i) : ℝ) ^ 2 := by
      exact Finset.sum_congr rfl (fun i _ => ray_square_entry k e δ i)
    _ = ∑ p : raySlots k, (rayHeight k p : ℝ) ^ 2 := ray_permuted k e

end BMSZ.Counting.Continuation.AV.Packet
