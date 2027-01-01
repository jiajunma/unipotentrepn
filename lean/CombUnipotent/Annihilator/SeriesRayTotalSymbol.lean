import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayListSymbol

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Every axis contributes once, including the empty axis set. -/
theorem ray_total_symbol (ls : List ℂ) (x : ι → ℝ) : rayEigenvalue (rayTests ι ls) x = raySymbolProduct ls x := by
  simp only [rayTests, raySymbolProduct]
  rw [ray_list_symbol, Finset.prod_map_toList]

end BMSZ.Counting.Continuation.AV.Packet
