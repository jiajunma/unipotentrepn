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

/-- Every placement occurs in the permutation description. -/
theorem ray_choice_place (m l : Fin n → ℕ) (e : ι ≃ raySlots (raySize m l)) (f : ι ≃ raySlots (raySize m l)) (δ : ι → Bool) :
    rayPlace m l e (f.trans e.symm, δ) = f := by
  apply Equiv.ext
  intro i
  exact e.apply_symm_apply (f i)

end BMSZ.Counting.Continuation.AV.Packet
