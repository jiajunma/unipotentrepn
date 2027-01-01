import CombUnipotent.Annihilator.SeriesRayMultiplier

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Collect all natural heights by the reference bijection. -/
theorem ray_symbol_reference (ls : List ℂ) (k : β → ℕ) (e₀ : ι ≃ raySlots k) (A : ι → ℕ)
    (hn : ∀ i, A i = rayHeight k (e₀ i)) :
    (∏ p : raySlots k, raySymbol ls ((rayHeight k p : ℝ) / 2)) = rayMultiplier ls A := by
  unfold rayMultiplier raySymbolProduct
  rw [← Equiv.prod_comp e₀ (fun p ↦ raySymbol ls ((rayHeight k p : ℝ) / 2))]
  apply Finset.prod_congr rfl
  intro i _
  change raySymbol ls ((rayHeight k (e₀ i) : ℝ) / 2) = raySymbol ls ((A i : ℝ) / 2)
  rw [hn i]

end BMSZ.Counting.Continuation.AV.Packet
