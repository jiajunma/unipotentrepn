import CombUnipotent.Annihilator.SeriesRayPolynomial
import CombUnipotent.Annihilator.SeriesRaySymbolPlaced

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- The full list of frequencies on a product term has the same symbol. -/
theorem ray_term_multiplier (ls : List ℂ) (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l)) (A : ι → ℕ)
    (hn : ∀ i, A i = rayHeight (raySize m l) (e i))
    (q : rayTermIndex ι m l) :
    raySymbolProduct ls (rayTermVector m l e q) = rayMultiplier ls A := by
  simpa only [rayTermVector] using ray_symbol_placed ls (raySize m l) (rayPlace m l e q.1) q.1.2 q.2 e A hn

end BMSZ.Counting.Continuation.AV.Packet
