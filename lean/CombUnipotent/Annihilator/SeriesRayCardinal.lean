import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- Convert the strict upper interval count to a real number. -/
theorem ray_cardinal (i : Fin n) : ((Finset.Ioi i).card : ℝ) = (n : ℝ) - 1 - i.val := by
  have hlt := i.isLt
  have hn : 1 ≤ n := by omega
  have hi : i.val ≤ n - 1 := by omega
  rw [Fin.card_Ioi i, Nat.cast_sub hi, Nat.cast_sub hn]
  simp

end BMSZ.Counting.Continuation.AV.Packet
