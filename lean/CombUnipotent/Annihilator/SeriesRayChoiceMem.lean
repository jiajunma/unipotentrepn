import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

/-- Membership imposes exactly the order within each block. -/
theorem ray_choice_mem (m l : Fin n → ℕ) (e : ι ≃ raySlots (raySize m l)) (A : ι → ℕ) (b : ι → ℝ) (p : rayChoice ι) : p ∈ rayChoices m l e A b ↔ rayOrder (raySize m l) (rayPlace m l e p) p.2 (rayAxis A) b := by
  simp only [rayChoices, Finset.mem_filter, Finset.mem_univ, true_and]

end BMSZ.Counting.Continuation.AV.Packet
