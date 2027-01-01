import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayOrderNatural
import CombUnipotent.Annihilator.SeriesRayChoiceInsert
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

/-- The reference bijection gives a leading term with the correct order. -/
theorem ray_choice_top
    (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (b : ι → ℝ)
    (hn : ∀ i, A i = rayHeight (raySize m l) (e i)) :
    ∃ p ∈ rayChoices m l e A b, rayVector m l e p = rayAxis A := by
  obtain ⟨δ, hx, ho⟩ := ray_order_natural (raySize m l) e A b hn
  obtain ⟨p, hp, he, hδ⟩ := ray_choice_insert m l e A b e δ ho
  refine ⟨p, hp, ?_⟩
  unfold rayVector
  rw [he, hδ]
  exact hx

end BMSZ.Counting.Continuation.AV.Packet
