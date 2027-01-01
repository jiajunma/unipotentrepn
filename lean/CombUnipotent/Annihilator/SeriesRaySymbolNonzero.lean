import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRayOppositeFactor

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- The product over all good coordinates is nonzero at one chosen frequency. -/
theorem ray_symbol_nonzero (ls : List ℂ) (A : ι → ℕ) (h : rayOpposite ls A) (i : ι) : raySymbol ls ((A i : ℝ) / 2) ≠ 0 := by
  unfold raySymbol
  apply List.prod_ne_zero
  intro hm
  obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
  obtain ⟨w, hw, ho⟩ := h i z hz
  exact ray_opposite_factor (A i) w z hw ho he

end BMSZ.Counting.Continuation.AV.Packet
