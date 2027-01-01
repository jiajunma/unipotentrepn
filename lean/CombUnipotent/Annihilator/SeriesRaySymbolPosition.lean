import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRaySymbolFrequency
import CombUnipotent.Annihilator.SeriesRaySymbolNegative

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- The even symbol reads the permuted slot. -/
theorem ray_symbol_position (ls : List ℂ) (k : β → ℕ) (π : rayMode k) (z : β)
    (j : Fin (k z + 1)) :
    raySymbol ls (rayFrequency (π z) j) =
      raySymbol ls (rayEntry k ⟨z, (π z).symm j⟩ / 2) := by
  rw [ray_symbol_frequency, ray_symbol_negative]

end BMSZ.Counting.Continuation.AV.Packet
