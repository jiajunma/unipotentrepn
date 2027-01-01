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

/-- Inverting the determinant permutation gives a signed half entry. -/
theorem ray_symbol_frequency (k : β → ℕ) (π : rayMode k) (z : β) (j : Fin (k z + 1)) :
    rayFrequency (π z) j = -(rayEntry k ⟨z, (π z).symm j⟩ / 2) := by
  simp only [rayFrequency, rayEntry]
  ring

end BMSZ.Counting.Continuation.AV.Packet
