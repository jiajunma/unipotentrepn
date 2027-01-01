import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayOrderExists
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- A matching of integer heights gives an ordered maximizing placement. -/
theorem ray_order_natural (k : β → ℕ) (e : ι ≃ raySlots k)
    (A : ι → ℕ) (b : ι → ℝ)
    (ha : ∀ i, A i = rayHeight k (e i)) :
    ∃ δ : ι → Bool, rayExponent k e δ = (fun i ↦ (A i : ℝ)) ∧
      rayOrder k e δ (fun i ↦ (A i : ℝ)) b := by
  apply ray_order_exists k e (fun i ↦ (A i : ℝ)) b
  intro i
  rw [ha i]

end BMSZ.Counting.Continuation.AV.Packet
