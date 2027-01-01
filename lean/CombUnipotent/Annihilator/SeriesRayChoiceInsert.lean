import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayChoicePlace
import CombUnipotent.Annihilator.SeriesRayChoiceMem
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

/-- Include an arbitrary ordered placement with its reciprocal choices. -/
theorem ray_choice_insert (m l : Fin n → ℕ) (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ) (b : ι → ℝ)
    (f : ι ≃ raySlots (raySize m l)) (δ : ι → Bool)
    (ho : rayOrder (raySize m l) f δ (rayAxis A) b) :
    ∃ p ∈ rayChoices m l e A b, rayPlace m l e p = f ∧ p.2 = δ := by
  refine ⟨(f.trans e.symm, δ), ?_, ray_choice_place m l e f δ, rfl⟩
  apply (ray_choice_mem m l e A b (f.trans e.symm, δ)).mpr
  rw [ray_choice_place m l e f δ]
  exact ho

end BMSZ.Counting.Continuation.AV.Packet
