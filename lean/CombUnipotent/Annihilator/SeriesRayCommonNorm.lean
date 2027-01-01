import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayFixedNorm
import CombUnipotent.Annihilator.SeriesRayPermuted
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- One realization of the common heights supplies the norm condition. -/
theorem ray_common_norm
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (e₀ : ι ≃ raySlots k)
    (A : ι → ℕ)
    (hn : ∀ i, A i = rayHeight k (e₀ i)) :
    (∑ i, (rayExponent k e δ i) ^ 2) = ∑ i, (A i : ℝ) ^ 2 := by
  rw [ray_fixed_norm k e δ, ← ray_permuted k e₀]
  apply Finset.sum_congr rfl
  intro i _
  rw [hn i]

end BMSZ.Counting.Continuation.AV.Packet
