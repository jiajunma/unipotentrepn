import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRaySymbolSquare
import CombUnipotent.Annihilator.SeriesRaySquared

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Reciprocal choices preserve the symbol. -/
theorem ray_symbol_sign (ls : List ℂ) (s : Bool) (x : ℝ) :
    raySymbol ls (raySign s * x) = raySymbol ls x := by
  apply ray_symbol_square
  rw [mul_pow, ray_squared, one_mul]

end BMSZ.Counting.Continuation.AV.Packet
