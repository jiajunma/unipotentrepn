import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

/-- An ordered placement and its reciprocal bits determine the choice. -/
theorem ray_choice_unique (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (p q : rayChoice ι)
    (he : rayPlace m l e p = rayPlace m l e q)
    (hδ : p.2 = q.2) : p = q := by
  apply Prod.ext
  · apply Equiv.ext
    intro i
    apply e.injective
    exact congrArg (fun f : ι ≃ raySlots (raySize m l) ↦ f i) he
  · exact hδ

end BMSZ.Counting.Continuation.AV.Packet
