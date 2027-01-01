import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayChoiceTerm
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

/-- The exact finite exponential sum on the quadratic path. -/
theorem ray_choice_sum
    (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (b : ι → ℝ)
    (c : ℂ)
    (s : ι → Bool)
    (t : ℝ) :
    raySeries m l e A b c s t = ∑ p ∈ rayChoices m l e A b,
      rayAmplitude m l e A b c p s t * ((Real.exp (axisLog (rayAxis A) b (rayVector m l e p) t) : ℝ) : ℂ) := by
  unfold raySeries
  apply Finset.sum_congr rfl
  intro p hp
  exact ray_choice_term m l e A b c p s t

end BMSZ.Counting.Continuation.AV.Packet
