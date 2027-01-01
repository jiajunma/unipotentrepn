import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRayHeight
import CombUnipotent.Annihilator.SeriesRaySymbolAbsolute

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Use the natural height at each position. -/
theorem ray_symbol_height (ls : List ℂ) (k : β → ℕ) (p : raySlots k) :
    raySymbol ls (rayEntry k p / 2) = raySymbol ls ((rayHeight k p : ℝ) / 2) := by
  simpa only [ray_height] using ray_symbol_absolute ls (rayEntry k p)

end BMSZ.Counting.Continuation.AV.Packet
