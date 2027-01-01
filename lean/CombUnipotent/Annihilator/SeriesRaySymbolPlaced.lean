import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRaySymbolOriginal
import CombUnipotent.Annihilator.SeriesRaySymbolSlots
import CombUnipotent.Annihilator.SeriesRaySymbolReference
import CombUnipotent.Annihilator.SeriesRaySymbolHeight

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- All simultaneous determinant permutations and reciprocal choices have the common multiplier. -/
theorem ray_symbol_placed
    (ls : List ℂ)
    (k : β → ℕ)
    (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (π : rayMode k)
    (e₀ : ι ≃ raySlots k)
    (A : ι → ℕ)
    (hn : ∀ i, A i = rayHeight k (e₀ i)) :
    raySymbolProduct ls (rayPlaced k e δ π) = rayMultiplier ls A := by
  rw [ray_symbol_original ls k e δ π, ray_symbol_slots ls k π,
    ← ray_symbol_reference ls k e₀ A hn]
  apply Finset.prod_congr rfl
  intro p hp
  exact ray_symbol_height ls k p

end BMSZ.Counting.Continuation.AV.Packet
