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

/-- The symbol is invariant under negation. -/
theorem ray_symbol_negative (ls : List ℂ) (x : ℝ) : raySymbol ls (-x) = raySymbol ls x := by
  exact ray_symbol_square ls (-x) x (by ring)

end BMSZ.Counting.Continuation.AV.Packet
