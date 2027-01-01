import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRaySymbolNonzero

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Opposite residues give a nonzero common multiplier, including both empty products. -/
theorem ray_multiplier_nonzero
    (ls : List ℂ)
    (A : ι → ℕ)
    (h : rayOpposite ls A) :
    rayMultiplier ls A ≠ 0 := by
  simp only [rayMultiplier, raySymbolProduct]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => ray_symbol_nonzero ls A h i

end BMSZ.Counting.Continuation.AV.Packet
