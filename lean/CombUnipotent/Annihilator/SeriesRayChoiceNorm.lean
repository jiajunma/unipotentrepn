import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayCommonNorm
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

/-- Every ordered assignment has the common squared norm. -/
theorem ray_choice_norm (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (b : ι → ℝ)
    (hn : ∀ i, A i = rayHeight (raySize m l) (e i))
    (p : rayChoice ι) :
    (∑ i, (rayVector m l e p i) ^ 2) = ∑ i, (rayAxis A i) ^ 2 := by
  exact ray_common_norm (raySize m l) (rayPlace m l e p) p.2 e A hn

end BMSZ.Counting.Continuation.AV.Packet
