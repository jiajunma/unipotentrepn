import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The signed entries strictly decrease within each block. -/
theorem ray_entry_order (k : β → ℕ) (z : β) (i j : Fin (k z + 1)) (h : i < j) : rayEntry k ⟨z, j⟩ < rayEntry k ⟨z, i⟩ := by
  unfold rayEntry
  change (k z : ℝ) - 2 * (j.val : ℝ) < (k z : ℝ) - 2 * (i.val : ℝ)
  have hij_nat : i.val < j.val := h
  have hij : (i.val : ℝ) < (j.val : ℝ) := by
    exact_mod_cast hij_nat
  linarith

end BMSZ.Counting.Continuation.AV.Packet
