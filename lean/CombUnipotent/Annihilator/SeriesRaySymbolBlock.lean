import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRaySymbolPosition

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- All determinant terms of a block yield the same product of symbols. -/
theorem ray_symbol_block (ls : List ℂ) (k : β → ℕ) (π : rayMode k) (z : β) :
    (∏ j : Fin (k z + 1), raySymbol ls (rayFrequency (π z) j)) =
      ∏ j : Fin (k z + 1), raySymbol ls (rayEntry k ⟨z, j⟩ / 2) := by
  simp only [ray_symbol_position ls k π z]
  exact Equiv.prod_comp (π z).symm (fun j : Fin (k z + 1) ↦ raySymbol ls (rayEntry k ⟨z, j⟩ / 2))

end BMSZ.Counting.Continuation.AV.Packet
