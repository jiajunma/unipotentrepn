import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayCoefficient
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- Any maximum recovers all the designated integer heights. -/
theorem ray_selected_height
    (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool) (A : ι → ℕ)
    (hx : rayExponent k e δ = (fun i ↦ (A i : ℝ))) (i : ι) :
    A i = rayHeight k (e i) := by
  have h := ray_coefficient k e δ i
  rw [hx] at h
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (A i : ℝ) by positivity)] at h
  exact_mod_cast h

end BMSZ.Counting.Continuation.AV.Packet
