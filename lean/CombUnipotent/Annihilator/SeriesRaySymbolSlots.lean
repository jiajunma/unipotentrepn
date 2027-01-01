import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRaySymbolBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Collect the invariant through the full dependent family of positions. -/
theorem ray_symbol_slots (ls : List ℂ) (k : β → ℕ) (π : rayMode k) :
    (∏ p : raySlots k, raySymbol ls (rayProfile k π p)) =
      (∏ p : raySlots k, raySymbol ls (rayEntry k p / 2)) := by
  simp only [raySlots, Fintype.prod_sigma, rayProfile]
  apply Finset.prod_congr rfl
  intro z hz
  exact ray_symbol_block ls k π z

end BMSZ.Counting.Continuation.AV.Packet
