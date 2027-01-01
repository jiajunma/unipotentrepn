import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRaySymbolSquare

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Absolute values preserve symbols at half the doubled entries. -/
theorem ray_symbol_absolute (ls : List ℂ) (x : ℝ) : raySymbol ls (x / 2) = raySymbol ls (abs x / 2) := by
  apply ray_symbol_square
  rw [div_pow, div_pow, sq_abs]

end BMSZ.Counting.Continuation.AV.Packet
