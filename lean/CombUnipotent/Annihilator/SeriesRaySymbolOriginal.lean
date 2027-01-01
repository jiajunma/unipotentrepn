import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRaySymbolSign

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Pass from the original axes to the positions. -/
theorem ray_symbol_original (ls : List ℂ) (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool) (π : rayMode k) :
    raySymbolProduct ls (rayPlaced k e δ π) =
      ∏ p : raySlots k, raySymbol ls (rayProfile k π p) := by
  unfold raySymbolProduct
  simp only [rayPlaced, ray_symbol_sign]
  exact Equiv.prod_comp e (fun p ↦ raySymbol ls (rayProfile k π p))

end BMSZ.Counting.Continuation.AV.Packet
